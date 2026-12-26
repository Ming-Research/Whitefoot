pub(in crate::semantic::check) mod calls;
pub(in crate::semantic::check) mod equality;
pub(in crate::semantic::check) mod flat_storage;
mod ownership;
mod places;

use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::TypeContext;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::sync::Arc;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::syntax::views::RelationForm;
use crate::{
    DeclarationClass, DeclarationId, DeferredUseRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};

use super::super::model::{
    CheckedConst, CheckedExpression, CheckedIntegerOperation, CheckedMode, CheckedNominalKind,
    CheckedProjectedDrop, CheckedSetTarget, CheckedType, CheckedValue, CheckedWritablePlace,
    FloatType, IntegerType,
};
use super::super::places::{PlaceRoot, PlaceSets, Places, ResolvedPlace};
use super::generics::GenericSubstitution;
use super::write_admission::WriteAdmission;
use super::{
    CheckStop, Checker, Constructor, EffectSet, FunctionSignature, LocalBinding, TypedExpression,
};

/// The most bytes the arguments of a function argument take where the name of
/// a type or an instance writes them out: longer ones are described in words.
const WRITTEN_ARGUMENTS: usize = 1_000;

#[derive(Clone, Copy, Eq, PartialEq)]
enum AccessKind {
    Read,
    Move,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(in crate::semantic::check) enum PlaceUseContext {
    Ordinary,
    /// The caller judges a referent without taking its owned value.
    InspectReferent,
}

#[derive(Clone, Copy)]
struct PlaceUseOptions {
    explicit_move: bool,
    /// Whether the use is a consumption [EXEC-3]: a written one, or a
    /// position that consumes its operand however it is written.
    consumes: bool,
    context: PlaceUseContext,
    loop_depth: usize,
}

fn declaration_class_phrase(class: DeclarationClass) -> &'static str {
    match class {
        DeclarationClass::Function => "a function",
        DeclarationClass::FunctionParameter => "a function parameter",
        DeclarationClass::NamedConst => "a named constant",
        DeclarationClass::ConstGeneric => "a const parameter",
        DeclarationClass::Value => "a value binding",
        DeclarationClass::GenericType => "a type parameter",
        DeclarationClass::NominalType => "a nominal type",
        DeclarationClass::StructConstructor => "a struct constructor",
        DeclarationClass::EnumVariant => "an enum variant",
        DeclarationClass::BuiltinBound => "a built-in bound",
        DeclarationClass::Interface => "a parameter-group abbreviation",
        DeclarationClass::Binding => "an argument-group abbreviation",
        DeclarationClass::Label => "a loop label",
        DeclarationClass::Invariant => "an invariant fact",
        DeclarationClass::OperationFamily => "an operation",
        DeclarationClass::Module => "a module alias",
    }
}

/// One exact-target identity and every storage path a place may name.
///
/// A reference that names one place uses that place as `identity`, so
/// distinct holders known to name the same place satisfy exact same-target
/// judgments. A true join carries one selected address at run time but no
/// statically selected member, so its identity remains rooted at the holder.
/// Structural judgments always range over all of `members`: effects, readonly
/// provenance, reference invalidation and overlap may not select one incoming
/// path or replace several roots by a common prefix [REF-1].
#[derive(Clone)]
pub(in crate::semantic::check) struct ResolvedPlaceSet {
    pub(in crate::semantic::check) identity: ResolvedPlace,
    pub(in crate::semantic::check) members: Places,
}

impl ResolvedPlaceSet {
    pub(in crate::semantic::check) fn one(sets: &Arc<PlaceSets>, place: ResolvedPlace) -> Self {
        Self {
            members: sets.one(&place),
            identity: place,
        }
    }

    pub(in crate::semantic::check) fn append_step(
        &mut self,
        step: super::super::places::PlaceStep,
    ) {
        self.identity.path.push(step);
        self.members = self.members.below([step]);
    }

    pub(in crate::semantic::check) fn extend_fields(&mut self, fields: &[u32]) {
        self.identity.extend_fields(fields);
        self.members = self.members.below(
            fields
                .iter()
                .copied()
                .map(super::super::places::PlaceStep::Field),
        );
    }
}

/// One formed and judged [SET-1] target.
///
/// v0.60 has one mutation statement: `set_stmt := "set" place "=" expr ";"`
/// [GRAM-4] writes exactly one place. The `replace` form, its [SET-2] class
/// inversion and the region-free demand it carried all went with the regions,
/// so the two-sided `MutationForm` has no subject and the target carries the
/// one resolved place it writes.
pub(in crate::semantic::check) struct MutationTarget {
    /// The source declaration the written place is rooted at: the value
    /// binding for a bare, field or subscript target, and the reference
    /// binding for a `^` target, whose [REF-2] validity is rechecked at
    /// the commit.
    pub(in crate::semantic::check) declaration: DeclarationId,
    /// The exact-target identity and complete set of places this target writes
    /// [REF-1, OWN-7].
    pub(in crate::semantic::check) place: ResolvedPlaceSet,
    /// The writability judgment's admission of the places of `place`, which
    /// the commit asks for.
    pub(in crate::semantic::check) admission: WriteAdmission,
    /// The reference binding the target is reached through, when it is
    /// `p^` or a path below one [SET-1]. Its [REF-2] validity is judged
    /// at target evaluation, after the right-hand side.
    pub(in crate::semantic::check) through_reference: Option<DeclarationId>,
    /// Whether the target uses the element-position judgment [MSR-2].
    pub(in crate::semantic::check) element: bool,
    pub(in crate::semantic::check) target: CheckedSetTarget,
    pub(in crate::semantic::check) effects: EffectSet,
    /// A capability this compiler does not implement at this target, carried
    /// rather than raised so that [DIAG-1]'s order holds: every source
    /// rejection of the statement is judged before the stop, and no
    /// capability limit stands in front of a rejection.
    pub(in crate::semantic::check) unsupported: Option<UnsupportedSemanticFeature>,
}

impl Checker<'_, '_> {
    /// Establish writability at the commit [SET-1, LIV-1].
    ///
    /// The loan state this re-read v0.59 is gone with the loans. What [SET-1]
    /// judges at target evaluation, after the right-hand side, is that a
    /// target reached through a reference is reached through a reference
    /// still valid there [REF-2].
    pub(super) fn revalidate_mutation_access(
        &mut self,
        through_reference: Option<DeclarationId>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let Some(declaration) = through_reference else {
            return Ok(());
        };
        let local = bindings
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        self.check_reference_valid(local, node)
    }
}

/// [WIN-3]'s own restructuring at an assignment over a linear place.
///
/// Assigning over an owned place releases the old value when it is affine and
/// is a hard error when it is linear, because no release exists for a linear
/// value: the writer takes it out and consumes it first.
pub(in crate::semantic::check) const WIN3_LINEAR_TARGET: &str =
    "take the linear value out and consume it before writing this place";

/// The roots [SET-1] admits for a written target, as the diagnostic names
/// them.
const SET1_WRITABLE_ROOTS: &str = "a live own-mode value binding, or a path below `^` of a reference whose \
     row declares that write";

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn check_set_target(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<MutationTarget, CheckStop> {
        self.check_mutation_target(context, node, bindings, loop_depth)
    }

    /// One [SET-1] target: the writability relation the rule states.
    ///
    /// The target is writable exactly when it is rooted in a live own-mode
    /// value binding, when it is `p^` or a path below it where `p` is a
    /// reference parameter whose declared row carries `writes` of that path,
    /// or when `p` is a local reference variable whose named path is itself
    /// writable [SET-1, EFF-1, EFF-5].
    fn check_mutation_target(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<MutationTarget, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let pbase = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if !self.types.declarations.tree.place_has_dereference(node)?
            && self.types.declarations.tree.children(pbase)?.is_empty()
        {
            let usage =
                self.types
                    .declarations
                    .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
            if matches!(
                usage.target(),
                ResolvedTarget::Source {
                    class: DeclarationClass::NamedConst,
                    ..
                }
            ) {
                return self.types.declarations.issue_node(
                    SemanticRule::Const2,
                    node,
                    SemanticIssueKind::ImmutableSetTarget,
                );
            }
            if let ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Value,
            } = usage.target()
                && bindings
                    .get(&declaration)
                    .is_some_and(|local| local.compiler_updated)
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Set1,
                    node,
                    SemanticIssueKind::InvalidSetTarget {
                        root_class: "compiler-updated counted binder".to_owned(),
                        required_classes: SET1_WRITABLE_ROOTS,
                        mechanical_fix: None,
                    },
                );
            }
        }
        let suffixes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Psuffix)?;
        if let Some(subscript) =
            self.indexing_subscript(check_context, node, &suffixes, bindings)?
        {
            return self.check_indexed_set_target(
                context, node, &suffixes, subscript, bindings, loop_depth,
            );
        }
        if self.types.declarations.tree.place_has_dereference(node)? {
            return self.check_dereferenced_set_target(context, node, bindings);
        }
        if !self.types.declarations.tree.children(pbase)?.is_empty() {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }

        let usage =
            self.types
                .declarations
                .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        let ResolvedTarget::Source { declaration, class } = usage.target() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        if class == DeclarationClass::NamedConst {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::ImmutableSetTarget,
            );
        }
        if class != DeclarationClass::Value {
            return self.types.declarations.issue_node(
                SemanticRule::Set1,
                node,
                SemanticIssueKind::InvalidSetTarget {
                    root_class: declaration_class_phrase(class).to_owned(),
                    required_classes: SET1_WRITABLE_ROOTS,
                    mechanical_fix: None,
                },
            );
        }

        let local = bindings
            .get(&declaration)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        // [REF-1] a `set` whose target is a reference variable and whose
        // right-hand side is a `borrow_expr` rebinds that name and writes no
        // storage, so [SET-1]'s value-target judgment does not apply to it.
        // That rebinding is recognized at the statement; reaching this
        // formation with a bare reference target means the right-hand side is
        // a value, which [TYPE-7] refuses with `p^`.
        if local.reference.is_some() && suffixes.is_empty() {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `p^`".to_owned(),
                },
            );
        }
        // [SET-1] a commit whose target is a complete binding reinitializes
        // that binding, so a dead one is the one root this formation admits;
        // every projected, dereferenced or subscripted target of a dead root
        // stays [OWN-1]'s rejection, because reinitializing one component of a
        // dead root would leave the rest uninitialized.
        if !local.live && !suffixes.is_empty() {
            return self.types.declarations.issue_node(
                self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own17),
                node,
                SemanticIssueKind::UseAfterMove {
                    mechanical_fix: super::repairs::REBIND_BEFORE_REUSE,
                },
            );
        }

        // [TYPE-2] a path that ends at or passes through a readonly field is
        // never a write target, and [TYPE-10] a window part is never a
        // written name at all. Both are decided against the type of the place
        // each suffix follows: x1 reserves neither vocabulary from a
        // declaration, so a source struct's own field spelled `len` or `next`
        // is an ordinary target.
        self.types
            .reject_reserved_write_members(check_context, node, &suffixes, local.ty)?;
        let (fields, ty) = if local.mode == CheckedMode::Own {
            let place =
                self.elaborate_local_place(check_context, node, &suffixes, &local, bindings)?;
            let Some(fields) = place.plain_fields() else {
                return self.check_elaborated_set_target(context, node, bindings, place);
            };
            (fields, place.ty)
        } else {
            // This is an invalid value assignment through a bare reference.
            // Preserve its field-error priority before SET-1's mode judgment.
            if self
                .types
                .place_path_reaches_box_content(check_context, &suffixes, local.ty)?
            {
                return self.check_dereferenced_set_target(context, node, bindings);
            }
            self.types
                .resolve_struct_path(check_context, &suffixes, local.ty)?
        };
        if local.mode != CheckedMode::Own {
            return self.types.declarations.issue_node(
                SemanticRule::Set1,
                node,
                SemanticIssueKind::InvalidSetTarget {
                    root_class: "a reference, which names a path rather than storage".to_owned(),
                    required_classes: SET1_WRITABLE_ROOTS,
                    mechanical_fix: None,
                },
            );
        }
        let resolved =
            ResolvedPlace::spelled(PlaceRoot::Binding(local.binding), false, fields.clone());
        // A dead root reached here has no suffixes and no old value to
        // release [SET-1]. Leave its reinitialization to the commit's
        // liveness judgment; a live target still owes [WIN-3] at entry.
        if local.live {
            self.types
                .check_mutation_target_class(check_context, node, ty)?;
        }
        let place = ResolvedPlaceSet::one(&self.types.places, resolved);
        let admission = self
            .types
            .admit_write(check_context, node, &place.members, bindings)?;
        let mut effects = EffectSet::NONE;
        for path in self.effect_paths_for_place(&place.members, bindings) {
            effects.add_write(path, &admission);
        }

        Ok(MutationTarget {
            declaration,
            place,
            admission,
            through_reference: None,
            element: false,
            target: CheckedSetTarget::Place(CheckedWritablePlace {
                binding: local.binding,
                fields,
                mode: local.mode,
                ty,
                declares: false,
            }),
            effects,
            unsupported: None,
        })
    }

    /// One checked mode's diagnostic label [GRAM-3].
    ///
    /// `own` names value mode without being a source annotation. Both
    /// reference kinds use `&`; `checked_value_name` renders the range
    /// brackets together with its element type [REF-1, REF-4].
    pub(in crate::semantic::check) fn checked_mode_name(
        mode: CheckedMode,
    ) -> Result<String, CheckStop> {
        Ok(match mode {
            CheckedMode::Own => "own".to_owned(),
            CheckedMode::Reference | CheckedMode::Range | CheckedMode::Run => "&".to_owned(),
        })
    }

    pub(super) fn check_expression(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_expression_in_context(
            context,
            node,
            bindings,
            loop_depth,
            PlaceUseContext::Ordinary,
        )
    }

    fn check_expression_in_context(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        place_context: PlaceUseContext,
    ) -> Result<TypedExpression, CheckStop> {
        // [GRAM-5, REL-1] a clause's relation is one operand, or two
        // operands around one operator token. Its operands are the same
        // written forms an `expr` selects between, so the two shapes share
        // every judgment below and differ only in where the operator and the
        // second operand hang.
        if matches!(
            self.types.declarations.tree.production(node)?,
            Production::ClauseExpr | Production::Relation
        ) {
            return self.check_clause_expression(
                context,
                node,
                bindings,
                loop_depth,
                place_context,
            );
        }
        // [GRAM-5] the only shape of an `expr` with more than one child is the
        // infix one.
        if let Some(tail) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::InfixTail)?
        {
            return self.check_infix(context, node, tail, bindings, loop_depth);
        }
        let child = self.types.declarations.tree.only_child(node)?;
        self.check_written_operand(context, child, bindings, loop_depth, place_context)
    }

    /// [GRAM-5, REL-1] one relation of a clause: one `affine_expr`, two
    /// around one operator, or a truth operation over relations. Each side is
    /// an affine expression of its own, whose factors may be a `call` and
    /// which therefore admits a measure term displaced by an affine
    /// expression on either side of the operator [MSR-5].
    fn check_clause_expression(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        place_context: PlaceUseContext,
    ) -> Result<TypedExpression, CheckStop> {
        match self.types.declarations.tree.relation_form(node)? {
            RelationForm::Affine(side) => {
                self.check_clause_affine(context, side, None, bindings, loop_depth, place_context)
            }
            RelationForm::Truth {
                operation,
                operands,
            } => {
                self.types
                    .declarations
                    .truth_operand_count(node, operation, &operands)?;
                let mut arguments = Vec::with_capacity(operands.len());
                for operand in operands {
                    let argument = self.check_expression(context, operand, bindings, loop_depth)?;
                    arguments.push((operand, argument));
                }
                self.types.boolean_operation(node, operation, arguments)
            }
            RelationForm::Unchanged(_) | RelationForm::Variant { .. } => self
                .types
                .declarations
                .unsupported(UnsupportedSemanticFeature::RelationForm, node),
            RelationForm::Comparison {
                left,
                operator,
                right,
            }
            | RelationForm::Domain {
                left,
                operator,
                right,
            } => {
                let operation = self.types.declarations.infix_operation(operator)?;
                self.types.preflight_value_equality(
                    context,
                    node,
                    operation,
                    &[left, right],
                    bindings,
                )?;
                let left = (
                    left,
                    self.check_clause_affine(
                        context,
                        left,
                        None,
                        bindings,
                        loop_depth,
                        PlaceUseContext::Ordinary,
                    )?,
                );
                let right = (
                    right,
                    self.check_clause_affine(
                        context,
                        right,
                        None,
                        bindings,
                        loop_depth,
                        PlaceUseContext::Ordinary,
                    )?,
                );
                self.types.check_integer_operation_operands(
                    context.check_context,
                    node,
                    operation,
                    vec![left, right],
                )
            }
        }
    }

    /// One `affine_expr`, `affine_term`, or `affine_factor` of a contract
    /// clause [MSR-5].
    ///
    /// `terms` bounds an `affine_expr`'s left-associative fold to its first
    /// `terms` `affine_term` children, so `a + b - c` is `(a + b) - c` with
    /// no rewriting of the source tree. Its `+`, `-`, and `*` denote the
    /// mathematical integer expression [INV-1] fixes; the [OP-1] rows named
    /// here are the exact ones, which carry no domain obligation of their own
    /// because a clause is never evaluated.
    fn check_clause_affine(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        terms: Option<usize>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        place_context: PlaceUseContext,
    ) -> Result<TypedExpression, CheckStop> {
        match self.types.declarations.tree.production(node)? {
            Production::AffineExpr => {
                let children = self.types.declarations.tree.children(node)?.to_vec();
                let count = terms.unwrap_or_else(|| children.len().div_ceil(2));
                let last = count
                    .checked_mul(2)
                    .and_then(|doubled| doubled.checked_sub(2))
                    .and_then(|index| children.get(index).copied())
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                if count == 1 {
                    return self.check_clause_affine(
                        context,
                        last,
                        None,
                        bindings,
                        loop_depth,
                        place_context,
                    );
                }
                let operator = children
                    .get(
                        count
                            .checked_mul(2)
                            .and_then(|doubled| doubled.checked_sub(3))
                            .ok_or(SemanticCompilerFailure::CounterOverflow)?,
                    )
                    .copied()
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                let operation = self.types.declarations.affine_add_operation(operator)?;
                let left = (
                    node,
                    self.check_clause_affine(
                        context,
                        node,
                        Some(count - 1),
                        bindings,
                        loop_depth,
                        PlaceUseContext::Ordinary,
                    )?,
                );
                let right = (
                    last,
                    self.check_clause_affine(
                        context,
                        last,
                        None,
                        bindings,
                        loop_depth,
                        PlaceUseContext::Ordinary,
                    )?,
                );
                self.types.check_integer_operation_operands(
                    context.check_context,
                    node,
                    operation,
                    vec![left, right],
                )
            }
            Production::AffineTerm => {
                let factors = self
                    .types
                    .declarations
                    .tree
                    .children_with(node, Production::AffineFactor)?;
                match factors.as_slice() {
                    [factor] => self.check_clause_affine(
                        context,
                        *factor,
                        None,
                        bindings,
                        loop_depth,
                        place_context,
                    ),
                    [left_node, right_node] => {
                        let left = (
                            *left_node,
                            self.check_clause_affine(
                                context,
                                *left_node,
                                None,
                                bindings,
                                loop_depth,
                                PlaceUseContext::Ordinary,
                            )?,
                        );
                        let right = (
                            *right_node,
                            self.check_clause_affine(
                                context,
                                *right_node,
                                None,
                                bindings,
                                loop_depth,
                                PlaceUseContext::Ordinary,
                            )?,
                        );
                        self.types.check_integer_operation_operands(
                            context.check_context,
                            node,
                            CheckedIntegerOperation::MultiplyExact,
                            vec![left, right],
                        )
                    }
                    _ => Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
                }
            }
            Production::AffineFactor => {
                let child = self.types.declarations.tree.only_child(node)?;
                self.check_clause_affine(context, child, None, bindings, loop_depth, place_context)
            }
            _ => self.check_written_operand(context, node, bindings, loop_depth, place_context),
        }
    }

    /// One written operand of an `expr` or a clause's relation [GRAM-5]: the
    /// `atom`, `call`, `construct`, or `truth_apply` the grammar selected.
    pub(in crate::semantic::check) fn check_written_operand(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        place_context: PlaceUseContext,
    ) -> Result<TypedExpression, CheckStop> {
        match self.types.declarations.tree.production(node)? {
            Production::Atom => {
                self.check_atom_in_context(context, node, bindings, loop_depth, place_context)
            }
            Production::Call if self.types.declarations.tree.is_constructor_call(node)? => {
                self.check_construct(context, node, bindings, loop_depth)
            }
            Production::Call => self.check_call(context, node, bindings, loop_depth),
            Production::TruthApply => {
                let operation = self.types.declarations.tree.truth_operation(node)?;
                let atoms = self
                    .types
                    .declarations
                    .tree
                    .children_with(node, Production::Atom)?;
                self.types
                    .declarations
                    .truth_operand_count(node, operation, &atoms)?;
                self.check_boolean_operation(context, node, operation, &atoms, bindings, loop_depth)
            }
            _ => Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        }
    }

    /// [OP-1] (ii) infix resolution: the operator token selects the row.
    ///
    /// [GRAM-9] admits exactly one operation per expression, so there is no
    /// precedence to apply — the left operand is the `expr`'s own atom and
    /// the right is the tail's. The row then takes the same judgment the
    /// named spelling takes.
    fn check_infix(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        tail: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let left = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Atom)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let operator = self.types.declarations.infix_operator_node(tail)?;
        let right = self
            .types
            .declarations
            .tree
            .first_child_with(tail, Production::Atom)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let operation = self.types.declarations.infix_operation(operator)?;
        self.check_integer_operation_row(
            context,
            node,
            operation,
            &[left, right],
            bindings,
            loop_depth,
        )
    }

    pub(super) fn check_atom(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_atom_in_context(
            context,
            node,
            bindings,
            loop_depth,
            PlaceUseContext::Ordinary,
        )
    }

    /// Checks an atom in a position whose owning rule decides whether the
    /// selected referent is admissible. Owned values still obey the ordinary
    /// OWN-1 spelling rule; only a referent can be inspected without taking it.
    pub(super) fn check_inspected_atom(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_atom_in_context(
            context,
            node,
            bindings,
            loop_depth,
            PlaceUseContext::InspectReferent,
        )
    }

    pub(super) fn check_call_argument_atom(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_atom_in_context(
            context,
            node,
            bindings,
            loop_depth,
            PlaceUseContext::Ordinary,
        )
    }

    fn check_atom_in_context(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        place_context: PlaceUseContext,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        if let Some(value) = self
            .types
            .postcondition_result_placeholder(check_context, node)?
        {
            return Ok(TypedExpression::owned(
                CheckedExpression::Constant(value),
                EffectSet::NONE,
            ));
        }
        if let Some(literal) = self
            .types
            .declarations
            .tree
            .direct_token_with(node, TerminalPredicate::Literal)?
        {
            let bytes = self.types.declarations.tree.token_bytes(literal)?;
            if crate::syntax::terminal::is_generic_numeric_literal(bytes) {
                return self.types.check_generic_numeric_identity(
                    context,
                    node,
                    bytes.first() == Some(&b'1'),
                );
            }
            return Ok(TypedExpression::owned(
                CheckedExpression::Constant(self.types.declarations.parse_literal(node, literal)?),
                EffectSet::NONE,
            ));
        }
        if let Some(place) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Place)?
        {
            let explicit_move = self
                .types
                .declarations
                .tree
                .has_fixed(node, FixedTerminal::Move)?;
            let value = self.check_place_use(
                context,
                node,
                place,
                bindings,
                PlaceUseOptions {
                    explicit_move,
                    consumes: explicit_move,
                    context: place_context,
                    loop_depth,
                },
            )?;
            return Ok(value);
        }
        if let Some(borrow) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::BorrowExpr)?
        {
            return self.check_borrow(context, borrow, bindings, loop_depth);
        }
        Err(SemanticCompilerFailure::InvalidCanonicalTree.into())
    }

    fn check_place_use(
        &mut self,
        context: FunctionContext<'_, '_>,
        use_node: NodeId,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        options: PlaceUseOptions,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let pbase = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let suffixes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Psuffix)?;
        if options.explicit_move
            || options.context == PlaceUseContext::Ordinary
            || !self.types.declarations.tree.place_has_dereference(node)?
        {
            self.reject_frozen_consume(
                check_context,
                node,
                pbase,
                &suffixes,
                bindings,
                options.explicit_move,
            )?;
        }
        if !suffixes.is_empty()
            && self.types.declarations.tree.children(pbase)?.is_empty()
            && let ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } = self
                .types
                .declarations
                .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?
                .target()
        {
            let constant = *self
                .types
                .constants
                .get(&declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return self.check_constant_storage_read(
                context, use_node, constant, &suffixes, bindings, options,
            );
        }
        // [OP-15, MSR-1] a measure is read over the place written before it,
        // and [ENT-2] clause (b) forms that place with subscripts as well as
        // field selections: `rows[0_u64].len` is a measure only when the
        // selected element type is measured; otherwise it is its field.
        // The subscript inside
        // the place keeps its ordinary [OP-4] obligation.
        if let Some(measure) = self.types.declarations.trailing_measure_member(&suffixes)?
            && let Some(subscript) = self.indexing_subscript(
                check_context,
                node,
                &suffixes[..suffixes.len() - 1],
                bindings,
            )?
        {
            return self.check_indexed_measure_use(
                context, use_node, node, &suffixes, subscript, measure, bindings, options,
            );
        }
        if let Some(subscript) =
            self.indexing_subscript(check_context, node, &suffixes, bindings)?
        {
            return self.check_index_use(
                context, use_node, node, &suffixes, subscript, bindings, options,
            );
        }
        // [TYPE-7] explicit reference paths use the addressed-place reader.
        // An ordinary local path is elaborated below before choosing its
        // reader: [TYPE-10] measure spellings may also name owned fields,
        // whose moves consume their whole owner under [WIN-3]. A real
        // measure has no plain field path and reaches that same reader.
        if self.types.declarations.tree.place_has_dereference(node)? {
            return self.check_dereferenced_place_use(
                check_context,
                use_node,
                node,
                bindings,
                options,
            );
        }
        // [MSR-3] an entry former's steps are the place's own, so a reference
        // read without `^` inside it is refused below as one outside it is.
        let projected_entry = check_context.active_postcondition.is_some()
            && self
                .types
                .declarations
                .tree
                .has_fixed(pbase, crate::FixedTerminal::Entry)?;
        if !self.types.declarations.tree.children(pbase)?.is_empty() && !projected_entry {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        let usage =
            self.types
                .declarations
                .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        let ResolvedTarget::Source { declaration, class } = usage.target() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        match class {
            DeclarationClass::Value => {
                let local = bindings
                    .get(&declaration)
                    .cloned()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                self.types.declarations.require_live(&local, use_node)?;
                // [REF-1, TYPE-7] a bare reference variable denotes the
                // reference itself, and the storage it names is reached only
                // through `^`, so a suffix chain written directly on one
                // is the [TYPE-7] missing-dereference rejection. The bare
                // read is a copy of a name, never a consume: a reference owns
                // no storage, so `move p` on one is [OWN-1]'s copy spelling.
                if local.mode.is_reference() {
                    if !suffixes.is_empty() {
                        return self.types.declarations.issue_node(
                            SemanticRule::Type7,
                            use_node,
                            SemanticIssueKind::MissingDereference {
                                mechanical_fix: self.reference_payload_repair(
                                    check_context,
                                    &local,
                                    &self.types.declarations.tree.source_spelling(node)?,
                                )?,
                            },
                        );
                    }
                    if options.explicit_move {
                        let consumption = self.ownership_issue(
                            check_context,
                            node,
                            local.ty,
                            true,
                            Some(local.mode),
                            None,
                        )?;
                        if self.types.declarations.rule_set() == crate::RuleSet::Active {
                            return self.types.declarations.issue_node(
                                SemanticRule::Own1,
                                use_node,
                                consumption,
                            );
                        }
                        // The rejection is certain, whether or not the
                        // reference is still valid [REF-2, DIAG-4].
                        self.defer_moved_reference(
                            check_context,
                            use_node,
                            node,
                            local.ty,
                            consumption,
                        )?;
                    } else {
                        self.check_bare_reference_valid(&local, use_node, node)?;
                    }
                    return Ok(TypedExpression {
                        expression: CheckedExpression::Binding {
                            carrier: self.types.declarations.tree.path(use_node)?.clone(),
                            binding: local.binding,
                            ty: local.ty,
                            consume_root: false,
                        },
                        mode: local.mode,
                        reference: local.reference.clone(),
                        // A bare reference variable selects the reference,
                        // not the place it names [TYPE-7, REF-1].
                        reference_value: true,
                        effects: EffectSet::NONE,
                        accesses: Vec::new(),
                    });
                }
                let place = self.elaborate_local_place(
                    check_context,
                    use_node,
                    &suffixes,
                    &local,
                    bindings,
                )?;
                let Some(fields) = place.plain_fields() else {
                    return self.check_elaborated_place_use(
                        check_context,
                        use_node,
                        node,
                        bindings,
                        options,
                        place,
                    );
                };
                let ty = place.ty;
                let copy = self.types.is_copy_type(check_context, ty)?;
                if options.explicit_move && copy && Checker::judges_class_spelling(check_context) {
                    return self.types.declarations.issue_node(
                        self.misspelled_use_rule(node, options.consumes)?,
                        use_node,
                        self.ownership_issue(check_context, node, ty, true, None, None)?,
                    );
                }
                if !copy && !options.explicit_move {
                    return self.types.declarations.issue_node(
                        self.misspelled_use_rule(node, options.consumes)?,
                        use_node,
                        self.ownership_issue(check_context, node, ty, false, None, None)?,
                    );
                }
                // [SET-1] a `move` of a target place of this statement's
                // commit, or of a place reached through one, is that target's
                // read-out: the previous value leaves, the root stays live,
                // and the same statement reinitializes the target. It is not
                // [OWN-1]'s root-killing consume and derives no residual
                // cleanup of the root's unselected content.
                self.check_commit_read(
                    &self
                        .types
                        .places
                        .one(&ResolvedPlace::fields(local.binding, fields.clone())),
                    use_node,
                )?;
                if copy {
                    self.body.note_commit_copy(
                        use_node,
                        &ResolvedPlace::fields(local.binding, fields.clone()),
                    );
                }
                let read_out = !copy
                    && options.explicit_move
                    && self.body.take_commit_read_out(&ResolvedPlace::fields(
                        local.binding,
                        fields.clone(),
                    ));
                // OWN-1 makes an affine projection consume its whole root.
                // Its residual cleanup destroys every unselected resource
                // field, so the loan access is the root rather than only the
                // selected projection. A read-out consumes exactly its own
                // place, so its access is that place.
                let access_fields = if copy || read_out {
                    fields.clone()
                } else {
                    Vec::new()
                };
                let access_kind = if copy {
                    AccessKind::Read
                } else {
                    AccessKind::Move
                };
                // [PROV-6] Check the enclosing declarations separately
                // from the parts left behind by the move.
                if !copy && !read_out && !fields.is_empty() {
                    self.types
                        .reject_nodrop_projection(check_context, place.nodrop_owner, node)?;
                    self.types
                        .reject_partial_consume(check_context, local.ty, &fields, node)?;
                }
                let residual_drops = if copy || read_out || fields.is_empty() {
                    Vec::new()
                } else {
                    let paths = self
                        .types
                        .residual_drop_paths(check_context, local.ty, &fields)?;
                    paths
                        .into_iter()
                        .map(|(fields, ty)| CheckedProjectedDrop { fields, ty })
                        .collect()
                };
                // [SET-1] after its read-out the target is dead for the
                // remainder of the right-hand side, and the commit reinitializes
                // it. At a complete binding that is exactly this binding's own
                // liveness, so the ordinary kill stands and the commit revives
                // it; at a projection the root keeps its other content and only
                // the target place is spent, which the commit's own read-out
                // record carries.
                if !copy && (!read_out || fields.is_empty()) {
                    bindings
                        .get_mut(&declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?
                        .live = false;
                }
                // [REF-2] a consume is one of the three invalidating actions:
                // a reference whose path is this place or has this place as a
                // prefix names storage the move has carried away, and
                // [REF-2] says a move never re-roots an existing reference.
                if !copy && !read_out {
                    let moved = self
                        .types
                        .places
                        .one(&ResolvedPlace::fields(local.binding, fields.clone()));
                    self.record_held_write(use_node, &moved);
                    self.types.invalidate_references(
                        bindings,
                        &moved,
                        &super::references::InvalidationEvent::PrefixMoved,
                    )?;
                    // [WIN-3, STOR-3] a move out of a field releases the
                    // owner's other affine parts here, and [REF-2] counts
                    // that compiler-derived release as an invalidating
                    // event for every reference at or below a released part.
                    for drop in &residual_drops {
                        self.types.invalidate_references(
                            bindings,
                            &self
                                .types
                                .places
                                .one(&ResolvedPlace::fields(local.binding, drop.fields.clone())),
                            &super::references::InvalidationEvent::PrefixReleased,
                        )?;
                    }
                    // [WIN-3] the move consumes the whole owner, so the root
                    // is a moved prefix of every remaining reference into it,
                    // its copy parts and the root itself included, exactly as
                    // a move out of `Box` content consumes the `Box`. The
                    // events above come first so a reference keeps the more
                    // specific one [REF-2].
                    if !fields.is_empty() {
                        self.types.invalidate_references(
                            bindings,
                            &self
                                .types
                                .places
                                .one(&ResolvedPlace::binding(local.binding)),
                            &super::references::InvalidationEvent::PrefixMoved,
                        )?;
                    }
                }
                // [SHARE-1, WIN-3] the consume also releases each unselected
                // resource part of the root here, which an atomic statement's
                // handle place may be, so every handle watch observes exactly
                // the parts this consume releases as well as the moved place.
                for drop in &residual_drops {
                    super::references::HandleWatch::observe(
                        bindings,
                        &self
                            .types
                            .places
                            .one(&ResolvedPlace::fields(local.binding, drop.fields.clone())),
                    );
                }
                let access = self
                    .types
                    .places
                    .one(&ResolvedPlace::fields(local.binding, access_fields));
                let mut effects = EffectSet::NONE;
                // [SET-1, EFF-2] a read-out reads the target's own storage,
                // exactly as [SET-2]'s exchange does, and the commit writes it.
                //
                // [EFF-1] a loan-bearing value's effect path names the viewed
                // backing state and not the descriptor, and merely moving,
                // returning or structurally repacking that value observes
                // none of it: a read *through* the view is the subscript's own
                // attribution. Before [S27] made the shared view copy this
                // guard was invisible, because a consume exhibited no read at
                // all; the copy spelling is what would otherwise have made
                // `return value;` declare a read of storage it never touches.
                if matches!(access_kind, AccessKind::Read) || read_out {
                    for path in self.effect_paths_for_place(&access, bindings) {
                        effects.add_read(path);
                    }
                }
                if fields.is_empty() {
                    Ok(TypedExpression::owned_with_access(
                        CheckedExpression::Binding {
                            carrier: self.types.declarations.tree.path(use_node)?.clone(),
                            binding: local.binding,
                            ty,
                            consume_root: !copy,
                        },
                        effects,
                        access,
                    ))
                } else {
                    Ok(TypedExpression::owned_with_access(
                        CheckedExpression::Project {
                            carrier: self.types.declarations.tree.path(use_node)?.clone(),
                            binding: local.binding,
                            fields,
                            ty,
                            consume_root: !copy && !read_out,
                            residual_drops,
                        },
                        effects,
                        access,
                    ))
                }
            }
            // [MSR-6] an in-scope const generic is a value wherever a named
            // const is. It is one `pbase` with no suffix, its
            // exact type is the `gparam`'s written integer type, and reading
            // it performs no operation and has the empty effect row.
            DeclarationClass::ConstGeneric => {
                if options.explicit_move {
                    return self.types.declarations.issue_node(
                        SemanticRule::Own1,
                        use_node,
                        self.ownership_issue(
                            check_context,
                            node,
                            CheckedType::Integer(self.types.const_generic_type(declaration)?),
                            true,
                            None,
                            None,
                        )?,
                    );
                }
                if !suffixes.is_empty() {
                    return self.types.declarations.issue_node(
                        SemanticRule::Type5,
                        use_node,
                        SemanticIssueKind::type_mismatch(
                            "a const generic read with no suffix",
                            "a suffix chain on an integer const generic",
                        ),
                    );
                }
                let ty = self.types.const_generic_type(declaration)?;
                let value = match function.substitution.const_argument(declaration) {
                    Some(CheckedConst::Value(value)) => CheckedValue::Integer { ty, bits: value },
                    // [FN-2, MSR-6] a const parameter this instance's caller
                    // supplied from a const parameter of its own is that
                    // caller's parameter here. Keeping this declaration would
                    // anchor the constant to a parameter nothing outside this
                    // instance can name, and every relation published over it
                    // would be dropped at the call.
                    Some(CheckedConst::Parameter(supplied)) => CheckedValue::ConstGeneric {
                        declaration: supplied,
                        ty,
                    },
                    // The one source-canonical symbolic instance keeps the
                    // declaration-anchored constant [ENT-2] clause (c) fixes.
                    _ => CheckedValue::ConstGeneric { declaration, ty },
                };
                Ok(TypedExpression::owned(
                    CheckedExpression::Constant(value),
                    EffectSet::NONE,
                ))
            }
            DeclarationClass::NamedConst => {
                if options.explicit_move {
                    let constant_id = self
                        .types
                        .constants
                        .get(&declaration)
                        .copied()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let constant_type = self.types.constant(constant_id)?.ty;
                    return self.types.declarations.issue_node(
                        SemanticRule::Own1,
                        use_node,
                        self.ownership_issue(check_context, node, constant_type, true, None, None)?,
                    );
                }
                let constant = self
                    .types
                    .constants
                    .get(&declaration)
                    .copied()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let constant = self.types.constant(constant)?;
                if !self.types.is_copy_type(check_context, constant.ty)? {
                    return self.types.declarations.issue_node(
                        self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own16),
                        use_node,
                        self.ownership_issue(
                            check_context,
                            node,
                            constant.ty,
                            false,
                            None,
                            Some(super::repairs::writer_ownership::constant().to_owned()),
                        )?,
                    );
                }
                // [CONST-2, OWN-1] a whole const read requires copy;
                // immutable static storage is rooted at no parameter [EFF-2].
                Ok(TypedExpression::owned(
                    CheckedExpression::NamedConstant {
                        constant: constant.id,
                        declaration,
                        value: constant.value.clone(),
                    },
                    EffectSet::NONE,
                ))
            }
            _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
        }
    }

    /// One [SET-1] target written `p^` or a path below one.
    ///
    /// [SET-1] makes such a target writable exactly when `p` is a reference
    /// parameter whose declared row carries `writes` of that path
    /// [EFF-1, EFF-5], or a local reference variable whose named path is
    /// itself writable. `^` of anything that is not a reference — a
    /// `Box` included, whose content is its field `inner` — is [TYPE-7]'s
    /// rejection, raised by the place resolver.
    fn check_dereferenced_set_target(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<MutationTarget, CheckStop> {
        let place = self.elaborate_value_place(context.check_context, node, node, bindings)?;
        self.check_elaborated_set_target(context, node, bindings, place)
    }

    fn check_elaborated_set_target(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        place: places::ElaboratedPlace,
    ) -> Result<MutationTarget, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        if place
            .resolved
            .members
            .roots()
            .iter()
            .any(|root| matches!(root, PlaceRoot::Constant(_)))
        {
            return self.types.declarations.issue_node(
                SemanticRule::Const2,
                node,
                SemanticIssueKind::ImmutableSetTarget,
            );
        }
        // The draft's [TYPE-2] condition 3: a measure is no target in any
        // module. A range's length reaches here, because its place is the
        // elements the reference names and no field of a declared shape.
        if self.types.declarations.rule_set() == crate::RuleSet::Draft
            && let Some(measure) = place.measure
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type2,
                node,
                SemanticIssueKind::ReadonlyWriteTarget {
                    spelling: measure.spelling().to_owned(),
                    mechanical_fix: Checker::READONLY_WRITE_TARGET_FIX,
                },
            );
        }
        let places = &place.resolved.members;
        let admission = self
            .types
            .admit_write(check_context, node, places, bindings)?;
        let local = bindings
            .get(&place.declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        self.check_reference_valid(local, node)?;
        if !self.reference_row_writes(function, places, bindings) {
            let mechanical_fix = self
                .rewritten_index_repair(context, node, places, bindings, None)
                .ok()
                .flatten();
            return self.types.declarations.issue_node(
                SemanticRule::Set1,
                node,
                SemanticIssueKind::InvalidSetTarget {
                    root_class: "a reference whose declared row does not write this path"
                        .to_owned(),
                    required_classes: SET1_WRITABLE_ROOTS,
                    mechanical_fix,
                },
            );
        }
        self.types
            .check_mutation_target_class(check_context, node, place.ty)?;
        let mut effects = EffectSet::NONE;
        for path in self.effect_paths_for_place(places, bindings) {
            effects.add_write(path, &admission);
        }
        let (binding, path, proof_base) = self
            .types
            .declarations
            .explicit_container_path(&place.expression, node)?;
        Ok(MutationTarget {
            declaration: place.declaration,
            place: place.resolved,
            admission,
            through_reference: Some(place.declaration),
            element: false,
            target: CheckedSetTarget::Storage(super::super::model::CheckedContainerRoot {
                root: PlaceRoot::Binding(binding),
                path,
                ty: place.ty,
                proof_base,
            }),
            effects,
            unsupported: None,
        })
    }

    pub(super) fn check_match_expression(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_expression_in_context(
            context,
            node,
            bindings,
            loop_depth,
            PlaceUseContext::InspectReferent,
        )
    }

    /// [PROV-6] the operand of struct destructuring, judged by [OWN-1]
    /// as an ordinary copying or consuming place use.
    pub(super) fn check_consumed_place(
        &mut self,
        context: FunctionContext<'_, '_>,
        use_node: NodeId,
        place: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        explicit_move: bool,
    ) -> Result<TypedExpression, CheckStop> {
        self.check_place_use(
            context,
            use_node,
            place,
            bindings,
            PlaceUseOptions {
                explicit_move,
                consumes: true,
                context: PlaceUseContext::Ordinary,
                loop_depth,
            },
        )
    }

    /// One `construct` of a nominal carrying `region_params` [FORM-8].
    ///
    /// Every other construct forms its instance from the written argument
    /// list and then checks its operands against that instance's fields.
    /// Here the operands come first, because they are what determines the
    /// instance: a field whose declared type names one of the declaration's
    /// region parameters supplies that region from its own actual, exactly as
    /// a parameter position supplies a callee's formal region at a call, and
    /// the position writes only the region parameters no field's declared
    /// type mentions. [TYPE-5]'s ground is untouched — construction still
    /// consults no expected nominal type, and it is the operands and the
    /// written list, never a destination, that fix the instance.
    ///
    /// The instance is formed once the regions are known and every operand is
    /// then compared against *its* declared field types by the ordinary exact
    /// [TYPE-5] equality, so a second operand naming a second store is a
    /// mismatch and not a second binding [PROV-1].
    fn check_instanced_construct(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        site: &super::ConstructorSite,
        constructor_name: String,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let written_fields = match self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::FieldinitList)?
        {
            Some(list) => self
                .types
                .declarations
                .tree
                .children_with(list, Production::Fieldinit)?,
            None => Vec::new(),
        };
        if written_fields.len() != site.shape.fields.len() {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::InvalidConstructionFields {
                    constructor: constructor_name,
                    declared_fields: site.shape.fields.clone(),
                },
            );
        }
        let mut atoms = Vec::with_capacity(written_fields.len());
        let mut operands = Vec::with_capacity(written_fields.len());
        let mut effects = EffectSet::NONE;
        for (written, declared) in written_fields.into_iter().zip(&site.shape.fields) {
            if self
                .types
                .declarations
                .deferred_use_at(written, DeferredUseRole::FieldInitializer)?
                .spelling()
                != *declared
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Gram8,
                    written,
                    SemanticIssueKind::InvalidConstructionFields {
                        constructor: constructor_name,
                        declared_fields: site.shape.fields.clone(),
                    },
                );
            }
            let atom = self
                .types
                .declarations
                .tree
                .first_child_with(written, Production::Atom)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let value = self.check_atom(context, atom, bindings, loop_depth)?;
            effects = effects.union(value.effects.clone());
            atoms.push(atom);
            operands.push(value);
        }
        let nominal =
            self.constructed_nominal(check_context, node, site, &[], &function.substitution)?;
        let declared_fields = match (&self.types.nominal(nominal)?.kind, site.variant) {
            (CheckedNominalKind::Struct { fields }, None) => fields.clone(),
            (CheckedNominalKind::Enum { variants }, Some(variant)) => variants
                .get(variant as usize)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
                .fields
                .clone(),
            _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
        };
        let mut fields = Vec::with_capacity(operands.len());
        for ((value, atom), declared) in operands.into_iter().zip(atoms).zip(&declared_fields) {
            if self.types.declarations.is_no_implicit_read(&value) {
                let expected = self.types.checked_value_name(CheckedMode::Own, declared.ty)?;
                return self.types.reject_reference(atom, &value, &expected);
            }
            if value.expression.ty() != declared.ty {
                return self.types.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        self.types.checked_type_name(declared.ty)?,
                        self.types.checked_type_name(value.expression.ty())?,
                    ),
                );
            }
            if value.mode != CheckedMode::Own {
                return self.types.declarations.issue_node(
                    SemanticRule::Type7,
                    atom,
                    SemanticIssueKind::MissingDereference {
                        mechanical_fix: "write `holder^`".to_owned(),
                    },
                );
            }
            fields.push(value.expression);
        }
        let carrier = self.types.declarations.tree.path(node)?.clone();
        let expression = match site.variant {
            // A struct with region parameters declares generics, so it
            // declares no type invariant [TYPE-11].
            None => CheckedExpression::ConstructStruct {
                carrier,
                nominal,
                fields,
                invariants: Vec::new(),
                invariant_arguments: Vec::new(),
            },
            Some(variant) => CheckedExpression::ConstructEnum {
                carrier,
                nominal,
                variant,
                fields,
            },
        };
        Ok(TypedExpression::owned(expression, effects))
    }

    /// The constructor the prelude variant `id` names at `node`, which writes
    /// its nominal's arguments. `True` and `False` construct no nominal.
    pub(super) fn prelude_constructor(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        id: crate::BuiltinPreludeId,
        substitution: &GenericSubstitution,
    ) -> Result<Constructor, CheckStop> {
        Ok(match id {
            // [TYPE-5] the prelude generic nominals are constructed
            // through these variant constructors, and they write the
            // nominal's arguments in every position, mandatorily:
            // `None()` has no operand to supply them and construction
            // never consults an expected nominal type [TYPE-6]. The
            // written arguments are read here exactly as
            // `generic_substitution` reads a source generic's, so both
            // classes cite TYPE-5 at the complete `construct`.
            crate::BuiltinPreludeId::NONE | crate::BuiltinPreludeId::SOME => {
                let value = self.option_type_argument_with(
                    check_context,
                    node,
                    substitution,
                )?;
                Constructor::Enum {
                    nominal: self
                        .types
                        .prelude_nominal(super::PreludeType::Option(value))?,
                    variant: u32::from(id == crate::BuiltinPreludeId::SOME),
                }
            }
            crate::BuiltinPreludeId::OK | crate::BuiltinPreludeId::ERR => {
                let (ok, error) = self.result_type_arguments_with(
                    check_context,
                    node,
                    substitution,
                )?;
                Constructor::Enum {
                    nominal: self
                        .types
                        .prelude_nominal(super::PreludeType::Result(ok, error))?,
                    variant: u32::from(id == crate::BuiltinPreludeId::ERR),
                }
            }
            crate::BuiltinPreludeId::OVERFLOW => Constructor::Enum {
                nominal: self.types.prelude_nominal(super::PreludeType::Overflow)?,
                variant: 0,
            },
            crate::BuiltinPreludeId::DIVIDE_BY_ZERO | crate::BuiltinPreludeId::DIV_OVERFLOW => {
                Constructor::Enum {
                    nominal: self.types.prelude_nominal(super::PreludeType::DivError)?,
                    variant: u32::from(id == crate::BuiltinPreludeId::DIV_OVERFLOW),
                }
            }
            crate::BuiltinPreludeId::OPEN
            | crate::BuiltinPreludeId::WRITTEN
            | crate::BuiltinPreludeId::KILLED => Constructor::Enum {
                nominal: self
                    .types
                    .prelude_nominal(super::PreludeType::DecisionState)?,
                variant: match id {
                    crate::BuiltinPreludeId::OPEN => 0,
                    crate::BuiltinPreludeId::WRITTEN => 1,
                    _ => 2,
                },
            },
            crate::BuiltinPreludeId::NEXT | crate::BuiltinPreludeId::NEEDS => {
                Constructor::Enum {
                    nominal: self.types.prelude_nominal(super::PreludeType::ScanStep)?,
                    variant: u32::from(id == crate::BuiltinPreludeId::NEEDS),
                }
            }
            crate::BuiltinPreludeId::NARROW_ERROR => Constructor::Enum {
                nominal: self
                    .types
                    .prelude_nominal(super::PreludeType::NarrowError)?,
                variant: 0,
            },
            _ => {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::PreludeNominalValues, node);
            }
        })
    }

    pub(super) fn check_construct(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let usage =
            self.types
                .declarations
                .use_at(check_context, node, LexicalUseRole::Construct)?;
        let constructor_name = usage.spelling().to_owned();
        // x1 [TYPE-2]: the four storage shapes and the cell are all the
        // prelude's opaque structs, and an opaque struct's constructor entry
        // exists to be refused. "A constructor `call` and a destructuring
        // `let_stmt` naming any of the five is refused by [TYPE-2] like every
        // opaque struct's", so the five cite one rule where the shapes used
        // to cite [TYPE-9] and the cell [TYPE-2].
        if let ResolvedTarget::Container(id) = usage.target() {
            let _ =
                crate::container_nominal(id).ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return self.types.declarations.issue_node(
                SemanticRule::Type2,
                node,
                SemanticIssueKind::ContainerConstruction {
                    nominal: constructor_name,
                    mechanical_fix: super::repairs::CONTAINER_CONSTRUCTION.to_owned(),
                },
            );
        }

        // GRAM-5 factors constructor and qualified-member prefixes through
        // one call node. Constructors still write nominal arguments directly
        // after the TYPEID, and every field remains named [TYPE-5, GRAM-8].
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Targs)?
            .is_some()
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                node,
                SemanticIssueKind::type_mismatch(
                    "constructor arguments immediately after its TYPEID",
                    "function-style :: arguments",
                ),
            );
        }
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::AtomList)?
            .is_some()
        {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::type_mismatch(
                    "named constructor fields in declaration order",
                    "positional constructor arguments",
                ),
            );
        }
        if matches!(usage.target(), ResolvedTarget::Prelude(id) if !matches!(id, crate::BuiltinPreludeId::NONE | crate::BuiltinPreludeId::SOME | crate::BuiltinPreludeId::OK | crate::BuiltinPreludeId::ERR))
            && self.types.declarations.tree.argument_list(node)?.is_some()
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                node,
                SemanticIssueKind::type_mismatch(
                    "a constructor with no nominal arguments",
                    "written nominal arguments",
                ),
            );
        }
        if let ResolvedTarget::Prelude(id) = usage.target()
            && matches!(
                id,
                crate::BuiltinPreludeId::TRUE | crate::BuiltinPreludeId::FALSE
            )
        {
            let value = match id {
                crate::BuiltinPreludeId::TRUE => CheckedValue::Bool(true),
                crate::BuiltinPreludeId::FALSE => CheckedValue::Bool(false),
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            };
            if self
                .types
                .declarations
                .tree
                .first_child_with(node, Production::FieldinitList)?
                .is_some()
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Gram8,
                    node,
                    SemanticIssueKind::InvalidConstructionFields {
                        constructor: constructor_name,
                        declared_fields: Vec::new(),
                    },
                );
            }
            return Ok(TypedExpression::owned(
                CheckedExpression::Constant(value),
                EffectSet::NONE,
            ));
        }
        let constructor = match usage.target() {
            ResolvedTarget::Source { declaration, .. } => {
                // [TYPE-2] an opaque struct has fields and no usable
                // constructor: the entry its declaration contributes exists
                // to be refused, and the refusal is sited at the complete
                // `call`.
                if self.types.is_opaque_struct_declaration(declaration)? {
                    return self.types.declarations.issue_node(
                        SemanticRule::Type2,
                        node,
                        SemanticIssueKind::ContainerConstruction {
                            nominal: constructor_name,
                            mechanical_fix: super::repairs::opaque_struct_constructed(
                                self.types.opaque_struct_kind(declaration)?,
                                self.types.declarations.rule_set(),
                            )
                            .to_owned(),
                        },
                    );
                }
                // [FORM-8] a nominal carrying `region_params` has its region
                // arguments determined by its field operands, so its
                // instance is formed after they are checked and not before.
                if let Some(site) = self.types.constructor_shape(declaration)? {
                    return self.check_instanced_construct(
                        context,
                        node,
                        bindings,
                        loop_depth,
                        &site,
                        constructor_name,
                    );
                }
                self.source_constructor(check_context, node, declaration, &function.substitution)?
            }
            ResolvedTarget::Prelude(id) => {
                self.prelude_constructor(check_context, node, id, &function.substitution)?
            }
            _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
        };
        let declared_fields = match constructor {
            Constructor::Struct(nominal) => match &self.types.nominal(nominal)?.kind {
                CheckedNominalKind::Struct { fields } => fields.clone(),
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            },
            Constructor::Enum { nominal, variant } => match &self.types.nominal(nominal)?.kind {
                CheckedNominalKind::Enum { variants } => variants
                    .get(variant as usize)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .fields
                    .clone(),
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            },
        };
        // [MOD-5, TYPE-2] a construction names every field [GRAM-8], so
        // outside the declaring module each must be published, and a
        // readonly field takes no value there.
        let (owner, variant) = match constructor {
            Constructor::Struct(nominal) => (nominal, None),
            Constructor::Enum { nominal, variant } => (nominal, Some(variant as usize)),
        };
        for (index, field) in declared_fields.iter().enumerate() {
            self.types.reject_inaccessible_field(
                check_context,
                owner,
                variant,
                index,
                &field.name,
                node,
            )?;
            if field.readonly
                && self
                    .types
                    .field_withholds_writes(check_context, owner, field)
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Mod5,
                    node,
                    SemanticIssueKind::InaccessibleField {
                        field: field.name.clone(),
                        reason: "a readonly field takes its value only from its declaring module, so a construction outside that module is refused; use one of its operations",
                    },
                );
            }
        }
        let written_fields = if let Some(list) = self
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
        let declared_field_names = declared_fields
            .iter()
            .map(|field| field.name.clone())
            .collect::<Vec<_>>();
        if written_fields.len() != declared_fields.len() {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                SemanticIssueKind::InvalidConstructionFields {
                    constructor: constructor_name,
                    declared_fields: declared_field_names,
                },
            );
        }
        let mut fields = Vec::with_capacity(written_fields.len());
        let mut operands = Vec::with_capacity(written_fields.len());
        let mut effects = EffectSet::NONE;
        for (written, declared) in written_fields.into_iter().zip(&declared_fields) {
            if self
                .types
                .declarations
                .deferred_use_at(written, DeferredUseRole::FieldInitializer)?
                .spelling()
                != declared.name
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Gram8,
                    written,
                    SemanticIssueKind::InvalidConstructionFields {
                        constructor: constructor_name,
                        declared_fields: declared_field_names,
                    },
                );
            }
            let atom = self
                .types
                .declarations
                .tree
                .first_child_with(written, Production::Atom)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let value = self.check_atom(context, atom, bindings, loop_depth)?;
            if self.types.declarations.is_no_implicit_read(&value) {
                let expected = self.types.checked_value_name(CheckedMode::Own, declared.ty)?;
                return self.types.reject_reference(atom, &value, &expected);
            }
            if value.expression.ty() != declared.ty {
                return self.types.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        self.types.checked_type_name(declared.ty)?,
                        self.types.checked_type_name(value.expression.ty())?,
                    ),
                );
            }
            if value.mode != CheckedMode::Own {
                return self.types.declarations.issue_node(
                    SemanticRule::Type7,
                    atom,
                    SemanticIssueKind::MissingDereference {
                        mechanical_fix: "write `holder^`".to_owned(),
                    },
                );
            }
            effects = effects.union(value.effects.clone());
            fields.push(value.expression.clone());
            operands.push((atom, declared.ty, value));
        }
        let expression = match constructor {
            Constructor::Struct(nominal) => {
                let carrier = self.types.declarations.tree.path(node)?.clone();
                let (invariants, invariant_arguments) =
                    self.construction_invariants(context, &carrier, nominal, &operands, bindings)?;
                CheckedExpression::ConstructStruct {
                    carrier,
                    nominal,
                    fields,
                    invariants,
                    invariant_arguments,
                }
            }
            Constructor::Enum { nominal, variant } => CheckedExpression::ConstructEnum {
                carrier: self.types.declarations.tree.path(node)?.clone(),
                nominal,
                variant,
                fields,
            },
        };
        Ok(TypedExpression::owned(expression, effects))
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// The source declaration a written place is rooted at, when its base is a
    /// bare name.
    ///
    /// A place with a `^` suffix is rooted in a holder rather than in the storage the
    /// place selects, so it answers `None`: the storage that place selects is
    /// the referent's, not the holder's. [SET-1] reads this to decide the one
    /// target shape it reinitializes from dead, the complete binding.
    pub(in crate::semantic::check) fn complete_binding_target(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
    ) -> Result<Option<DeclarationId>, CheckStop> {
        let Some(pbase) = self.tree.first_child_with(place, Production::Pbase)? else {
            return Ok(None);
        };
        if self.tree.place_has_dereference(place)? || !self.tree.children(pbase)?.is_empty() {
            return Ok(None);
        }
        let usage = self.use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        Ok(match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Value,
            } => Some(declaration),
            _ => None,
        })
    }
    /// One region as the source spells it, or its dense identity when the
    /// declaration is not reachable.
    ///
    /// A rendering is presentation: a region a diagnostic cannot name must not
    /// turn a source rejection into a compiler failure. A region the grammar
    /// leaves unwritten has no source spelling at all: resolution mints it
    /// under a name no source token can form, and rendering that name would
    /// name a region the writer cannot write. It renders as the empty string,
    /// which is exactly how the source spells it, and every caller that
    /// splices a region into a longer form drops the separator with it.
    pub(in crate::semantic::check) fn region_spelling(&self, region: DeclarationId) -> String {
        let spelling = self
            .declaration_spelling(region)
            .unwrap_or_else(|_| format!("'region#{}", region.index()));
        if spelling.starts_with("'0_") {
            return String::new();
        }
        spelling
    }
    /// The [OP-1] row one `affine_add_op` names [GRAM-4].
    fn affine_add_operation(&self, operator: NodeId) -> Result<CheckedIntegerOperation, CheckStop> {
        let [terminal] = self.tree.direct_token_indices(operator)? else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        Ok(match self.tree.token_bytes(*terminal)? {
            b"+" => CheckedIntegerOperation::AddExact,
            b"-" => CheckedIntegerOperation::SubtractExact,
            _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        })
    }
    /// The operator child of an `infix_tail`: its `infix_op` or its
    /// `compare_op` node, whichever the tail selected [GRAM-5].
    pub(super) fn infix_operator_node(&self, tail: NodeId) -> Result<NodeId, CheckStop> {
        if let Some(operator) = self.tree.first_child_with(tail, Production::InfixOp)? {
            return Ok(operator);
        }
        self.tree
            .first_child_with(tail, Production::CompareOp)?
            .ok_or_else(|| SemanticCompilerFailure::InvalidCanonicalTree.into())
    }
    /// [OP-1] the exact operator token, and the row it spells.
    ///
    /// Bare `+ - * / %` are proof-required exact rows; `defined` names their
    /// total Bool domain queries. The remaining suffixes keep their existing
    /// value-result policies. Equality shares this token mapping, then selects
    /// the value-equality judgment; ordering keeps the integer judgment.
    pub(super) fn infix_operation(
        &self,
        operator: NodeId,
    ) -> Result<CheckedIntegerOperation, CheckStop> {
        let [terminal] = self.tree.direct_token_indices(operator)? else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        Ok(match self.tree.token_bytes(*terminal)? {
            b"+" => CheckedIntegerOperation::AddExact,
            b"+defined" => CheckedIntegerOperation::AddDefined,
            b"+wrap" => CheckedIntegerOperation::AddWrap,
            b"+checked" => CheckedIntegerOperation::AddChecked,
            b"+sat" => CheckedIntegerOperation::AddSaturating,
            b"-" => CheckedIntegerOperation::SubtractExact,
            b"-defined" => CheckedIntegerOperation::SubtractDefined,
            b"-wrap" => CheckedIntegerOperation::SubtractWrap,
            b"-checked" => CheckedIntegerOperation::SubtractChecked,
            b"-sat" => CheckedIntegerOperation::SubtractSaturating,
            b"*" => CheckedIntegerOperation::MultiplyExact,
            b"*defined" => CheckedIntegerOperation::MultiplyDefined,
            b"*wrap" => CheckedIntegerOperation::MultiplyWrap,
            b"*checked" => CheckedIntegerOperation::MultiplyChecked,
            b"*sat" => CheckedIntegerOperation::MultiplySaturating,
            b"/" => CheckedIntegerOperation::DivideExact,
            b"/defined" => CheckedIntegerOperation::DivideDefined,
            b"/checked" => CheckedIntegerOperation::DivideChecked,
            b"%" => CheckedIntegerOperation::RemainderExact,
            b"%defined" => CheckedIntegerOperation::RemainderDefined,
            b"%checked" => CheckedIntegerOperation::RemainderChecked,
            b"==" => CheckedIntegerOperation::Equal,
            b"!=" => CheckedIntegerOperation::NotEqual,
            b"<" => CheckedIntegerOperation::Less,
            b"<=" => CheckedIntegerOperation::LessEqual,
            b">" => CheckedIntegerOperation::Greater,
            b">=" => CheckedIntegerOperation::GreaterEqual,
            _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        })
    }
    /// The `borrow_expr` that is the complete written content of `expression`,
    /// if any: the position [OWN-14] names for the returned reborrow.
    ///
    /// An infix expression is a fresh operation result rather than a written
    /// borrow, so it answers `None` like any other non-borrow shape.
    pub(super) fn complete_borrow_expression(
        &self,
        expression: NodeId,
    ) -> Result<Option<NodeId>, CheckStop> {
        let Some(child) = self.tree.sole_expression_child(expression)? else {
            return Ok(None);
        };
        if self.tree.production(child)? != Production::Atom {
            return Ok(None);
        }
        Ok(self.tree.first_child_with(child, Production::BorrowExpr)?)
    }
}

impl<'unit> TypeContext<'unit> {
    /// [WIN-3] the final selected type's class judgment at a `set` target.
    ///
    /// Assigning over a live owned place releases the old value when it is
    /// affine and is a hard error when it is linear: a linear value has no
    /// release. A complete binding already dead at statement entry bypasses
    /// this judgment: its [SET-1] reinitialization releases nothing. v0.59's
    /// copy-only demand and its region-free companion were [SET-2]'s and went
    /// with `replace`.
    fn check_mutation_target_class(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        ty: CheckedType,
    ) -> Result<(), CheckStop> {
        if matches!(
            self.linearity_class(check_context, ty)?,
            super::linearity::LinearityClass::Linear
        ) {
            return self.declarations.issue_node(
                self.declarations.cited(SemanticRule::Win3, SemanticRule::Win4),
                node,
                SemanticIssueKind::LinearAssignmentTarget {
                    target_type: self.checked_type_name(ty)?,
                    mechanical_fix: WIN3_LINEAR_TARGET,
                },
            );
        }
        Ok(())
    }
    /// One value's exact semantic mode and type, as `own u64`, `&Counter`,
    /// or `&[u8]`, using [GRAM-3]'s mode/type notation for diagnostics.
    pub(in crate::semantic::check) fn checked_value_name(
        &self,
        mode: CheckedMode,
        ty: CheckedType,
    ) -> Result<String, CheckStop> {
        // [TYPE-8, REF-4] `&[T]` is one reference kind written around its
        // element type, not a reference to one element: what the checked
        // value carries is the element type, so rendering the mode and the
        // type apart would name `&T` where the source wrote the range.
        if mode == CheckedMode::Run {
            return Ok(format!("&Run<{}>", self.checked_type_name(ty)?));
        }
        if mode == CheckedMode::Range {
            return Ok(format!("&[{}]", self.checked_type_name(ty)?));
        }
        let mode = Checker::checked_mode_name(mode)?;
        let ty = self.checked_type_name(ty)?;
        // [FORM-2] attaches `&` to what follows it, so the rendering must not
        // insert a separator the written form does not have.
        Ok(if mode.ends_with('&') {
            format!("{mode}{ty}")
        } else {
            format!("{mode} {ty}")
        })
    }
    /// Aggregate constants need the same concrete type spelling as checker
    /// payloads, including generic arguments absent from interned names.
    pub(in crate::semantic::check) fn diagnostic_constant_type_spellings(
        &self,
    ) -> HashMap<CheckedType, String> {
        let mut spellings = HashMap::new();
        let mut pending = self
            .checked_constants
            .iter()
            .map(|constant| &constant.value)
            .collect::<Vec<_>>();
        while let Some(value) = pending.pop() {
            match value {
                crate::semantic::CheckedValue::Array { elements, .. } => {
                    pending.extend(elements);
                }
                crate::semantic::CheckedValue::Struct { ty, fields }
                | crate::semantic::CheckedValue::Enum { ty, fields, .. } => {
                    if !spellings.contains_key(ty)
                        && let Ok(name) = self.checked_type_name(*ty)
                    {
                        spellings.insert(*ty, name);
                    }
                    pending.extend(fields);
                }
                _ => {}
            }
        }
        spellings
    }

    pub(super) fn checked_type_name(&self, ty: CheckedType) -> Result<String, CheckStop> {
        Ok(match ty {
            CheckedType::Unit => "unit".to_owned(),
            CheckedType::Bool => "Bool".to_owned(),
            CheckedType::Integer(integer) => match integer {
                IntegerType::I8 => "i8",
                IntegerType::I16 => "i16",
                IntegerType::I32 => "i32",
                IntegerType::I64 => "i64",
                IntegerType::U8 => "u8",
                IntegerType::U16 => "u16",
                IntegerType::U32 => "u32",
                IntegerType::U64 => "u64",
            }
            .to_owned(),
            CheckedType::Float(float) => match float {
                FloatType::F32 => "f32",
                FloatType::F64 => "f64",
            }
            .to_owned(),
            // [FN-2] a type parameter is written by its own name, whatever
            // its bound.
            CheckedType::Generic(declaration)
            | CheckedType::GenericInt(declaration)
            | CheckedType::GenericFloat(declaration) => {
                self.declarations.declaration_spelling(declaration)?
            }
            // An instance of a generic declaration writes its type and const
            // arguments after the declared name [GRAM-3, FN-2], and a `Box`
            // its content type [TYPE-9]; the interned nominal name keys the
            // instance and is not a source spelling. [S20] a nominal's region
            // arguments are components of its type name [TYPE-2] and lead
            // that list, so the two sides of a [TYPE-5] mismatch between
            // `BlockPool<'a>` and `BlockPool<'b>` are not the same word twice.
            CheckedType::Nominal(id) => {
                if let CheckedNominalKind::Box { content, .. } = self.nominal(id)?.kind {
                    let name = if content.is_frozen() { "Frozen" } else { "Box" };
                    return Ok(format!(
                        "{name}<{}>",
                        self.checked_type_name(content.read())?
                    ));
                }
                let written = match self.source_nominal_instance_entry(id)? {
                    Some((template, substitution)) if substitution.len() > 0 => {
                        match self.nominal_templates.get(template) {
                            Some(template) => self
                                .generic_argument_spellings(
                                    &template.generic_parameters,
                                    substitution,
                                )?
                                .map(|arguments| (template.name.clone(), arguments)),
                            None => None,
                        }
                    }
                    _ => None,
                };
                let (name, mut arguments) = match written {
                    Some(written) => written,
                    None => (self.nominal(id)?.name.clone(), Vec::new()),
                };
                if let Some(axis) = self.nominal_region_axis(id)? {
                    let regions = axis
                        .iter()
                        .map(|(_, actual)| self.declarations.region_spelling(*actual))
                        .filter(|spelling| !spelling.is_empty());
                    arguments = regions.chain(arguments).collect();
                }
                if arguments.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", arguments.join(", "))
                }
            }
            // [TYPE-9]'s own spellings: the constant-capacity placement
            // writes its capacity and the runtime-capacity one writes only
            // its element.
            CheckedType::Array { element, length } => {
                let length = self.checked_const_name(length)?;
                format!(
                    "Array<{}, {length}>",
                    self.checked_type_name(self.element_type(element)?)?
                )
            }
            CheckedType::KeySet => "KeySet".to_owned(),
            // [PRE-1] `Entries<V>` is written with the value type, and
            // its element is the `Option<V>` each entry is [SHARE-2].
            CheckedType::Entries { element } => {
                let entry = self.element_type(element)?;
                let value = match entry {
                    CheckedType::Nominal(id) => match &self.nominal(id)?.kind {
                        CheckedNominalKind::Enum { variants } => {
                            variants
                                .iter()
                                .find_map(|variant| match variant.fields.as_slice() {
                                    [field] => Some(field.ty),
                                    _ => None,
                                })
                        }
                        _ => None,
                    },
                    _ => None,
                }
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                format!("Entries<{}>", self.checked_type_name(value)?)
            }
            CheckedType::Buffer { element } => {
                format!(
                    "Array<{}>",
                    self.checked_type_name(self.element_type(element)?)?
                )
            }
            CheckedType::Segments { element } => {
                format!(
                    "Segments<{}>",
                    self.checked_type_name(self.element_type(element)?)?
                )
            }
            CheckedType::Window {
                shape,
                element,
                capacity,
            } => {
                let element = self.checked_type_name(self.element_type(element)?)?;
                let shape = shape.spelling();
                match capacity {
                    Some(capacity) => {
                        let capacity = self.checked_const_name(capacity)?;
                        format!("{shape}<{element}, {capacity}>")
                    }
                    None => format!("{shape}<{element}>"),
                }
            }
        })
    }
    pub(super) fn checked_const_name(&self, value: CheckedConst) -> Result<String, CheckStop> {
        Ok(match value {
            CheckedConst::Value(value) => value.to_string(),
            CheckedConst::Parameter(declaration) => {
                self.declarations.declaration_spelling(declaration)?
            }
            CheckedConst::Derived(id) => {
                let derived = self.derived_const(id)?;
                format!(
                    "{} {} {}",
                    self.checked_const_name(derived.left)?,
                    derived.operation.spelling(),
                    self.checked_const_name(derived.right)?
                )
            }
        })
    }
    /// One generic instance's written `targ` list [GRAM-3]: each parameter's
    /// argument in declaration order, a type and a const in their canonical
    /// spelling and a function argument as `fn` and the instance it names.
    /// `None` when the substitution does not bind every parameter, which the
    /// caller renders by the declared name alone.
    fn generic_argument_spellings(
        &self,
        parameters: &[super::generics::GenericParameter],
        substitution: &super::generics::GenericSubstitution,
    ) -> Result<Option<Vec<String>>, CheckStop> {
        let mut spellings = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            let key = parameter.key();
            let Some((_, argument)) = substitution
                .entries()
                .iter()
                .find(|(candidate, _)| *candidate == key)
            else {
                return Ok(None);
            };
            spellings.push(match *argument {
                super::generics::GenericArgument::Type(ty) => self.checked_type_name(ty)?,
                super::generics::GenericArgument::Const(value) => self.checked_const_name(value)?,
                super::generics::GenericArgument::Function(function) => {
                    format!("fn {}", self.function_argument_spelling(function)?)
                }
            });
        }
        Ok(Some(spellings))
    }
    /// The callee one function argument names [GRAM-2 `function_arg`]: the
    /// instance it selects when one exists, and otherwise the declaration
    /// or formal parameter it names. Where its own arguments take more than
    /// [`WRITTEN_ARGUMENTS`] bytes, they are described in words: a function
    /// that names another twice would double the text at each level. The
    /// description holds a digest of them, so that two types which differ in
    /// such arguments alone never read the same.
    fn function_argument_spelling(
        &self,
        function: super::behavior::FunctionArgument,
    ) -> Result<String, CheckStop> {
        let reference = match function {
            super::behavior::FunctionArgument::Source { reference, .. } => Some(reference),
            super::behavior::FunctionArgument::Parameter(_) => None,
        };
        if let Some(known) = reference.and_then(|id| self.behavior.spellings.borrow().get(&id).cloned()) {
            return Ok(known);
        }
        if let Some(signature) = self
            .function_argument_instance(function)
            .ok()
            .and_then(|instance| self.signatures.get(instance.0 as usize))
        {
            let unnamed = self.behavior.unnamed.get();
            let mut spelling = self.render_function_instance(signature)?;
            if spelling.len() > signature.name.len() + WRITTEN_ARGUMENTS {
                let digest = crate::spec::sha256::digest(spelling.as_bytes());
                let mut words = "arguments too long to write out, digest ".to_owned();
                for byte in &digest[..8] {
                    let _ = write!(words, "{byte:02x}");
                }
                spelling = format!("{}::<{}>", signature.name, crate::diagnostic_repairs::described(&words));
            }
            // Below a function that has no instance yet the text may change.
            if let Some(id) = reference
                && self.behavior.unnamed.get() == unnamed
            {
                self.behavior.spellings.borrow_mut().insert(id, spelling.clone());
            }
            return Ok(spelling);
        }
        let declaration = match function {
            super::behavior::FunctionArgument::Source { reference, .. } => {
                let reference = self.function_reference(reference)?;
                if reference.substitution.len() > 0 {
                    self.behavior.unnamed.set(self.behavior.unnamed.get() + 1);
                }
                reference.declaration
            }
            super::behavior::FunctionArgument::Parameter(parameter) => match parameter {
                super::generics::GenericParameterKey::Source(declaration)
                | super::generics::GenericParameterKey::Member {
                    member: declaration,
                    ..
                } => declaration,
            },
        };
        self.declarations.declaration_spelling(declaration)
    }
    /// One function instance in the spelling a call writes to select it
    /// [FN-2, GRAM-3]: the declared name, then `::` and the `targ` list of
    /// its substitution. A nongeneric function is its name alone, and so is
    /// an operand-directed [PRE-1] row, whose operand supplies its arguments
    /// and whose call writes none [OP-10]. The instance's internal symbol
    /// keys lowering and is not a source spelling.
    pub(in crate::semantic::check) fn render_function_instance(
        &self,
        signature: &FunctionSignature,
    ) -> Result<String, CheckStop> {
        self.render_function_instance_with_name(signature, &signature.name)
    }
    /// The call's written path retains its module alias or package root;
    /// the checked substitution supplies the concrete instance arguments.
    pub(in crate::semantic::check) fn render_called_function(
        &self,
        signature: &FunctionSignature,
        call: NodeId,
    ) -> Result<String, CheckStop> {
        let callee = self
            .declarations
            .tree
            .first_child_with(call, Production::Callee)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let name = self.declarations.tree.source_spelling(callee)?;
        self.render_function_instance_with_name(signature, &name)
    }
    fn render_function_instance_with_name(
        &self,
        signature: &FunctionSignature,
        name: &str,
    ) -> Result<String, CheckStop> {
        let Some(template) = self
            .templates_by_declaration
            .get(&signature.declaration)
            .and_then(|index| self.function_templates.get(*index))
        else {
            return Ok(name.to_owned());
        };
        if template.generic_parameters.is_empty()
            || signature.substitution.len() == 0
            || self
                .declarations
                .operand_directed_row_index(template)?
                .is_some()
        {
            return Ok(name.to_owned());
        }
        Ok(
            match self
                .generic_argument_spellings(&template.generic_parameters, &signature.substitution)?
            {
                Some(arguments) => format!("{}::<{}>", name, arguments.join(", ")),
                None => name.to_owned(),
            },
        )
    }
    /// Resolves a run of field-selection suffixes over one starting type.
    /// Callers pass the suffix chain to walk — every suffix for a whole
    /// place, or the chain before a subscript for that subscript's base. A
    /// subscript suffix inside the walked run selects through a composite
    /// element value, which this version does not implement.
    pub(super) fn resolve_struct_path(
        &self,
        check_context: &CheckContext<'_>,
        suffixes: &[NodeId],
        mut ty: CheckedType,
    ) -> Result<(Vec<u32>, CheckedType), CheckStop> {
        let mut fields = Vec::new();
        for &suffix in suffixes {
            let member = self.elaborate_place_member(check_context, suffix, ty)?;
            let places::PlaceMember::Field {
                index,
                ty: selected,
                ..
            } = member
            else {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            fields.push(index);
            ty = selected;
        }
        Ok((fields, ty))
    }
    pub(in crate::semantic::check) fn check_generic_numeric_identity(
        &self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        one: bool,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let usage =
            self.declarations
                .use_at(check_context, node, LexicalUseRole::GenericNumericSuffix)?;
        let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::GenericType,
        } = usage.target()
        else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let ty = function
            .substitution
            .type_argument(declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let value = match ty {
            CheckedType::Integer(ty) => CheckedValue::Integer {
                ty,
                bits: u64::from(one),
            },
            CheckedType::Float(FloatType::F32) => CheckedValue::Float {
                ty: FloatType::F32,
                bits: if one { 0x3f80_0000 } else { 0 },
            },
            CheckedType::Float(FloatType::F64) => CheckedValue::Float {
                ty: FloatType::F64,
                bits: if one { 0x3ff0_0000_0000_0000 } else { 0 },
            },
            CheckedType::GenericInt(_) | CheckedType::GenericFloat(_) => {
                CheckedValue::NumericIdentity { ty, one }
            }
            _ => {
                return self.declarations.issue_node(
                    SemanticRule::Form5,
                    node,
                    SemanticIssueKind::type_mismatch(
                        "an integer or float type, whose 0 and 1 this form names",
                        self.checked_type_name(ty)?,
                    ),
                );
            }
        };
        Ok(TypedExpression::owned(
            CheckedExpression::Constant(value),
            EffectSet::NONE,
        ))
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_function_class_has_a_source_phrase() {
        // A function is outside `pbase`'s lookup domain, so SET-1 refuses
        // this bare set target first; pin its class rendering directly.
        assert_eq!(
            super::declaration_class_phrase(crate::DeclarationClass::Function),
            "a function"
        );
    }
}
