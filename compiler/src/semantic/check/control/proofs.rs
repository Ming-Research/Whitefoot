use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::TypeContext;
use std::collections::{HashMap, HashSet};

use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::super::entailment::affine::{
    AffineCheckError, AffineCheckState, AffineExpression, AffineTermId,
    normalize_bounded_less_equal,
};
use super::super::super::model::{
    CheckedAffineExpression, CheckedAffineExpressionKind, CheckedAffineRelation, CheckedExpression,
    CheckedMeasure, CheckedMode, CheckedProofMultiplicity, CheckedProofUse, CheckedProofUseSource,
    CheckedSourceProof, CheckedStatement, CheckedType, CheckedValue, IntegerType, NominalId, WindowShape,
};
use super::super::super::{RelationPlace, SemanticUnsupported};
use super::super::references::RequiredReferent;
use super::super::types::SelectedPlaceType;
use super::super::super::kernel::certificate::Multiplicity;
use super::super::super::kernel::certificate::recording::{
    self as certificate_recording, Retired, WrittenCertificate, WrittenPremise, WrittenStep,
};
use super::super::super::kernel::relation::recording::Site;
use super::super::super::kernel::relation::{DomainSide, FormationFailure, Operand, Read, Root, Version};
use super::super::relation_shadow::{Decided, Judged, RelationSite, Shadow};
use super::super::{CheckStop, Checker, EffectSet, LocalBinding};
use super::StatementResult;

/// The semantic owner of the shared proof-only affine expression grammar.
/// The syntax and arithmetic limits are identical; only lookup roles and
/// source diagnostics differ.
#[derive(Clone, Copy)]
pub(super) enum AffineProofOwner {
    InvariantTarget,
    ProofUse,
}

impl AffineProofOwner {
    const fn value_role(self) -> LexicalUseRole {
        match self {
            Self::InvariantTarget => LexicalUseRole::InvariantValue,
            Self::ProofUse => LexicalUseRole::ProofValue,
        }
    }
}

#[derive(Clone, Copy)]
struct OrderedRelationNormalization {
    reverse: bool,
    bound: i128,
    /// [INV-1] `a == b` normalizes to the bound pair `a-b <= 0` and
    /// `b-a <= 0`; the record below carries the first and this flag the
    /// second.
    equality: bool,
}

impl<'unit> Checker<'_, 'unit> {
    /// [`Self::check_ordered_affine_relation`] for a local invariant's target
    /// or a relation one of its steps writes. The flow has no value for a
    /// measure below a computed subscript offset, which a contract clause
    /// stops at too; [`Self::admit_measure_offsets`] has rejected the offsets
    /// the active rules do not admit. Under the draft's rules the new checker
    /// has one, so the first such stop of the invariant is kept in `stopped`
    /// and the relation formed.
    #[allow(clippy::too_many_arguments)]
    fn check_local_relation(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
        stopped: &mut Option<SemanticUnsupported>,
    ) -> Result<CheckedAffineRelation, CheckStop> {
        let relation =
            self.check_ordered_affine_relation(context, node, bindings, allowed_values, loop_depth, owner)?;
        if relation.reads_a_computed_place() {
            let declarations = &self.types.declarations;
            match declarations.unsupported(crate::UnsupportedSemanticFeature::CompositeValues, node) {
                Err(CheckStop::Unsupported(stop)) if declarations.rule_set() == crate::RuleSet::Draft => {
                    *stopped = stopped.take().or(Some(stop));
                }
                outcome => return outcome,
            }
        }
        Ok(relation)
    }

    /// What the active checker reads of a relation one of the local
    /// invariant's own parts writes, at `judged.node`. Where the new checker
    /// alone judges the part, `stopped` keeps its stop, the first.
    fn local_part<T>(
        &mut self,
        judged: Judged<'_>,
        shadow: Option<Shadow>,
        active: Result<T, CheckStop>,
        stopped: &mut Option<SemanticUnsupported>,
    ) -> Result<Decided<T>, CheckStop> {
        let decided = self.decided(judged, shadow, active)?;
        if let Decided::Moves(stop) = &decided {
            *stopped = stopped.take().or_else(|| Some(stop.clone()));
        }
        Ok(decided)
    }

    pub(super) fn check_local_invariant(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let declaration = self
            .types
            .declarations
            .declaration_at(node, crate::DeclarationRole::Invariant)?;
        let identifiers = self.types.declarations.tree.direct_identifiers(node)?;
        let [name_token] = identifiers.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let name = std::str::from_utf8(self.types.declarations.tree.token_bytes(*name_token)?)
            .map_err(|_| SemanticCompilerFailure::InvalidSourceEncoding)?
            .to_owned();
        if name != declaration.spelling() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }

        let allowed_values = bindings.keys().copied().collect::<HashSet<_>>();
        // Every step is kept before the active checker judges the target or
        // any step, since it stops at the first that fails.
        if certificate_recording::active() || self.keeps_contracts() {
            self.shadow_certificate(context, node, &name, bindings, None);
        }
        let site = RelationSite {
            site: Site::LocalInvariant,
            check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations: None,
            binder: None,
        };
        let judged = |node| Judged { check_context, bindings: Some(bindings), node, postcondition: None };
        let shadow = self.shadow_relation(site, node);
        let mut stopped = None;
        let formed = self.check_local_relation(
            context,
            node,
            bindings,
            &allowed_values,
            loop_depth,
            AffineProofOwner::InvariantTarget,
            &mut stopped,
        );
        let target = match self.local_part(judged(node), shadow, formed, &mut stopped)? {
            Decided::Active(target) => Some(target),
            Decided::Moves(_) => None,
            // [REL-3] it owes nothing here and states no fact, and its
            // certificate has no target: the block keeps no statement of it.
            Decided::Inactive(_) => {
                let node_path = self.types.declarations.tree.path(node)?.clone();
                self.deactivate(context.function.id, RelationPlace::LocalInvariant, &node_path);
                self.body.inactive_invariants.insert(declaration.id());
                let inactive = CheckedSourceProof {
                    node_path,
                    declaration: declaration.id(),
                    name,
                    target: None,
                    uses: Vec::new(),
                };
                return Ok(Checker::continuing_statement(CheckedStatement::Proof(inactive), EffectSet::NONE));
            }
        };
        let target_moves = target.is_none();
        let premise_nodes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::ProofUse)?;
        let mut uses = Vec::with_capacity(premise_nodes.len());
        for premise_node in premise_nodes {
            // [GRAM-4] the premise the use cites is a `use_premise` node: a
            // relation premise delimits its relation with parentheses and
            // carries two affine expressions around a `compare_op`; a named
            // premise is exactly the one IDENT it cites.
            let premise_children = self
                .types
                .declarations
                .tree
                .children_with(premise_node, Production::UsePremise)?;
            let [premise] = premise_children.as_slice() else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            let premise = *premise;
            let relation_form = !self
                .types
                .declarations
                .tree
                .children_with(premise, Production::AffineExpr)?
                .is_empty();
            let range_instance = self
                .types
                .declarations
                .tree
                .first_child_with(premise, Production::AtomList)?
                .is_some();
            // RANGE-4 owns all multiplicity refusals for an instance, including
            // zero and explicit one; the ordinary multiplier grammar is unchanged.
            let multiplicity = if range_instance {
                CheckedProofMultiplicity::Literal(1)
            } else {
                self.types
                    .invariant_use_multiplicity(check_context, premise_node, bindings)?
            };
            let source = if relation_form {
                let shadow = self.shadow_premise(site, premise)?;
                let formed = self.check_local_relation(
                    context,
                    premise,
                    bindings,
                    &allowed_values,
                    loop_depth,
                    AffineProofOwner::ProofUse,
                    &mut stopped,
                );
                match self.local_part(judged(premise), shadow, formed, &mut stopped)? {
                    Decided::Active(relation) => CheckedProofUseSource::Relation(relation),
                    Decided::Moves(_) => CheckedProofUseSource::Moved,
                    // [PRF-1] an inactive step states nothing.
                    Decided::Inactive(_) => continue,
                }
            } else {
                let usage = self.types.declarations.use_at(
                    check_context,
                    premise,
                    LexicalUseRole::InvariantFact,
                )?;
                let ResolvedTarget::Source { declaration, .. } = usage.target() else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                let instance = self
                    .types
                    .declarations
                    .tree
                    .first_child_with(premise, Production::AtomList)?
                    .is_some();
                if instance || self.body.range_facts.declares(declaration) {
                    let shadow = if instance { self.shadow_premise(site, premise)? } else { None };
                    let formed = self.check_local_range_use(
                        context,
                        premise_node,
                        premise,
                        declaration,
                        bindings,
                    );
                    match self.local_part(judged(premise), shadow, formed, &mut stopped)? {
                        Decided::Active(Some(instance)) => CheckedProofUseSource::Range(instance),
                        // The fact has no active form, so nothing has judged
                        // what the step's values read.
                        Decided::Active(None) => {
                            self.judge_premise_reads(site, judged(premise))?;
                            continue;
                        }
                        Decided::Moves(_) => CheckedProofUseSource::Moved,
                        Decided::Inactive(_) => continue,
                    }
                } else if self.body.inactive_invariants.contains(&declaration) {
                    continue;
                } else if self.body.computed_invariants.contains(&declaration) {
                    return self
                        .types
                        .declarations
                        .unsupported(crate::UnsupportedSemanticFeature::CompositeValues, premise);
                } else {
                    CheckedProofUseSource::Named(declaration)
                }
            };
            uses.push(CheckedProofUse {
                node_path: self.types.declarations.tree.path(premise_node)?.clone(),
                multiplicity,
                source,
            });
        }

        let node_path = self.types.declarations.tree.path(node)?.clone();
        if let Some(stop) = stopped {
            // Where the target has an active form, its records owe its reads.
            let kept = (stop, !target_moves);
            let clause = self.moved_clause(context.function.id, RelationPlace::LocalInvariant, &node_path, kept)?;
            self.body.moved_invariants.push(clause);
            self.body.computed_invariants.insert(declaration.id());
        }
        Ok(Checker::continuing_statement(
            CheckedStatement::Proof(CheckedSourceProof {
                node_path,
                declaration: declaration.id(),
                name,
                target,
                uses,
            }),
            EffectSet::NONE,
        ))
    }

    /// Keeps the separation certificate written on the counted loop's
    /// `apart` clause at `node` [PAR-3], its two iteration names read as one
    /// iteration's binder each.
    pub(super) fn shadow_apart_certificate(
        &self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) {
        let Ok(names) = self
            .types
            .declarations
            .declarations_at(node, crate::DeclarationRole::ApartBinder)
        else {
            return;
        };
        let [first, second] = names.as_slice() else {
            return;
        };
        self.shadow_certificate(context, node, "apart", bindings, Some([first.id(), second.id()]));
    }

    /// Keeps the certificate written after the local invariant at `node` as
    /// the new checker reads it [PRF-1, PRF-2]: in the unit's contract table
    /// where it is filled, and in a test's recording.
    ///
    /// A counted loop's separation certificate is kept the same way, where
    /// `iterations` names its two iterations [PAR-3].
    pub(super) fn shadow_certificate(
        &self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        name: &str,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        iterations: Option<[DeclarationId; 2]>,
    ) {
        let tree = &self.types.declarations.tree;
        let Ok(uses) = tree.children_with(node, Production::ProofUse) else {
            return;
        };
        if uses.is_empty() {
            return;
        }
        let site = RelationSite {
            site: Site::LocalInvariant,
            check_context: context.check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations,
            binder: None,
        };
        let Ok(invariant) = tree.path(node) else {
            return;
        };
        let mut steps = Vec::with_capacity(uses.len());
        for step in uses {
            // A step the recorder cannot read is kept, as the new checker's
            // gap, so the certificate is still judged as far as it reaches.
            let written = self.written_step(site, step, bindings).unwrap_or_else(|| WrittenStep {
                node: tree.path(step).map_or_else(|_| invariant.clone(), Clone::clone),
                spelling: tree.source_spelling(step).unwrap_or_default(),
                premise: WrittenPremise::Unread(
                    "its premise, its name's lookup or its multiplicity does not resolve as the draft reads it"
                        .to_owned(),
                ),
                multiplicity: None,
            });
            steps.push(written);
        }
        let certificate = WrittenCertificate {
            invariant: invariant.clone(),
            name: name.to_owned(),
            concrete: !self.at_symbolic_instance(&site),
            steps,
        };
        if self.keeps_contracts() {
            self.keep_certificate(context.function.id, certificate.clone());
        }
        certificate_recording::record_certificate(certificate);
    }

    /// One `proof_use` as written: its premise formed in the local
    /// invariant's environment, its name's lexical lookup, and its
    /// multiplicity; `None` where the canonical tree breaks its shape.
    fn written_step(
        &self,
        site: RelationSite<'_>,
        step: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<WrittenStep> {
        let tree = &self.types.declarations.tree;
        let premises = tree.children_with(step, Production::UsePremise).ok()?;
        let [premise] = premises.as_slice() else {
            return None;
        };
        let premise = *premise;
        let decimal = tree
            .direct_token_with(step, crate::syntax::terminal::TerminalPredicate::Digits)
            .ok()?
            .is_some();
        let multiplied = !tree.direct_identifiers(step).ok()?.is_empty();
        let comparison = !tree.children_with(premise, Production::AffineExpr).ok()?.is_empty();
        let applied = tree.first_child_with(premise, Production::AtomList).ok()?;
        let written = if decimal {
            WrittenPremise::Retired(Retired::DecimalMultiplicity)
        } else if comparison {
            let (formed, text) = self.form_in(site, premise);
            WrittenPremise::Comparison {
                formed,
                subscripts: text.subscripts,
                payloads: text.payloads,
                shape: self.written_comparison_in(site, premise),
            }
        } else if multiplied {
            WrittenPremise::Retired(Retired::MultipliedName)
        } else if let Some(list) = applied {
            let identifiers = tree.direct_identifiers(premise).ok()?;
            let name = std::str::from_utf8(tree.token_bytes(*identifiers.first()?).ok()?)
                .ok()?
                .to_owned();
            let atoms = tree.children_with(list, Production::Atom).ok()?;
            let arguments = self.form_atoms_in(site, &atoms);
            // [PRF-2] A pending argument prevents reading the values, but
            // the first argument's declared type still selects a name.
            // Recover only its type, retaining the original PRF-1 failure.
            let lookup = |operands: &[Operand]| match operands.first() {
                Some(Operand::Place(_, CheckedType::Nominal(nominal), _)) => {
                    self.struct_of(*nominal).map(|declaration| (declaration, *nominal))
                }
                _ => None,
            };
            let first_type = match &arguments {
                Ok(operands) => lookup(&operands.values),
                Err(FormationFailure::Pending(_)) => {
                    let context = CheckContext { pending_reads: None, ..*site.check_context };
                    let type_site = RelationSite { check_context: &context, ..site };
                    self.form_atoms_in(type_site, atoms.first_chunk::<1>()?).ok().and_then(|first| lookup(&first.values))
                }
                _ => None,
            };
            WrittenPremise::Named {
                name,
                arguments,
                lexical: self.lexical_range_fact(site, premise),
                first_type,
            }
        } else {
            WrittenPremise::Retired(Retired::BareName)
        };
        let multiplicity = if multiplied && comparison && !decimal {
            Some(self.written_multiplicity(site, step, bindings)?)
        } else {
            None
        };
        Some(WrittenStep {
            node: tree.path(step).ok()?.clone(),
            spelling: tree.source_spelling(step).ok()?,
            premise: written,
            multiplicity,
        })
    }

    /// The struct declaration `nominal` instantiates, whatever its
    /// substitution [FN-2]; none for a nominal no source struct declares.
    fn struct_of(&self, nominal: NominalId) -> Option<DeclarationId> {
        let (template, _) = self.types.source_nominal_instance_entry(nominal).ok()??;
        Some(self.types.nominal_templates.get(template)?.declaration)
    }

    /// The node of the range fact a named step's name resolves to in its
    /// scope, the lexical lookup [PRF-2]: a range requirement of the
    /// function or a range invariant of an enclosing loop header.
    fn lexical_range_fact(&self, site: RelationSite<'_>, premise: NodeId) -> Option<crate::NodePath> {
        let usage = self
            .types
            .declarations
            .use_at(site.check_context, premise, LexicalUseRole::InvariantFact)
            .ok()?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return None;
        };
        let record = self.types.declarations.resolved.declaration(declaration)?;
        (record.role() == crate::DeclarationRole::RangeFact).then(|| record.origin().node().clone())
    }

    /// A multiplied step's multiplicity, resolved as the draft reads it
    /// [PRF-1]: a binding, read where the step is, or a named const.
    fn written_multiplicity(
        &self,
        site: RelationSite<'_>,
        step: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<Multiplicity> {
        let tree = &self.types.declarations.tree;
        let identifiers = tree.direct_identifiers(step).ok()?;
        let spelling = std::str::from_utf8(tree.token_bytes(*identifiers.first()?).ok()?)
            .ok()?
            .to_owned();
        let declarations = &self.types.declarations;
        let roles = &[LexicalUseRole::ProofValue];
        if let Some(read) = declarations.pending_read(site.check_context, step, roles) {
            return Some(Multiplicity::Pending(Box::new(read)));
        }
        let usage = declarations.use_at_roles(site.check_context, step, roles).ok()?;
        match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } => Some(
                match self
                    .types
                    .affine_named_const(declaration, step, AffineProofOwner::ProofUse)
                {
                    Ok((value, ty)) => Multiplicity::Const {
                        spelling,
                        value,
                        ty: CheckedType::Integer(ty),
                    },
                    Err(_) => Multiplicity::NotInteger { spelling },
                },
            ),
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Value,
            } => {
                let local = bindings.get(&declaration)?;
                let root = site
                    .function
                    .and_then(|function| {
                        function
                            .parameters
                            .iter()
                            .position(|parameter| parameter.declaration == declaration)
                    })
                    .and_then(|position| u32::try_from(position).ok())
                    .map_or(Root::Local(local.binding), Root::Parameter);
                Some(Multiplicity::Binding {
                    spelling,
                    read: Read {
                        root,
                        steps: Vec::new(),
                        version: Version::AtPoint,
                        domain: DomainSide::ProvedBefore,
                    },
                    ty: local.ty,
                    live: local.live,
                })
            }
            _ => None,
        }
    }

    pub(super) fn check_ordered_affine_relation(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
    ) -> Result<CheckedAffineRelation, CheckStop> {
        let expressions = self
            .types
            .declarations
            .tree
            .children_with(node, Production::AffineExpr)?;
        let [left_node, right_node] = expressions.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        // [DIAG-1] Only this relation's places participate in TYPE-7
        // preflight. Each step forms after the target and its multiplier.
        for &side in &expressions {
            self.types
                .check_range_referent_places(context.check_context, side, bindings)?;
        }
        let normalization = self
            .types
            .declarations
            .ordered_relation_normalization(owner, node)?;
        let left = self.check_affine_expression(
            context,
            *left_node,
            bindings,
            allowed_values,
            loop_depth,
            owner,
        )?;
        let right = self.check_affine_expression(
            context,
            *right_node,
            bindings,
            allowed_values,
            loop_depth,
            owner,
        )?;
        let mut relation = CheckedAffineRelation {
            node_path: self.types.declarations.tree.path(node)?.clone(),
            left,
            right,
            bound: normalization.bound,
            equality: normalization.equality,
        };
        if normalization.reverse {
            std::mem::swap(&mut relation.left, &mut relation.right);
        }
        self.types
            .declarations
            .validate_affine_relation(node, &relation, owner)?;
        Ok(relation)
    }

    fn check_affine_expression(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
    ) -> Result<CheckedAffineExpression, CheckStop> {
        enum Formation {
            Expression(NodeId),
            Term(NodeId),
            Factor(NodeId),
            Group,
            Add { node: NodeId, subtract: bool },
            Multiply(NodeId),
        }

        // Grouping is not an extra affine node or a source depth limit.
        // Keep source-order formation on the heap, like normalization, so
        // a nested factor cannot exhaust the host stack before INV-1 runs.
        let mut pending = vec![Formation::Expression(node)];
        let mut values: Vec<(CheckedAffineExpression, Option<(i128, IntegerType)>)> = Vec::new();
        while let Some(next) = pending.pop() {
            match next {
                Formation::Expression(node) => {
                    let children = self.types.declarations.tree.children(node)?;
                    let Some((&first, rest)) = children.split_first() else {
                        return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
                    };
                    if self.types.declarations.tree.production(first)? != Production::AffineTerm
                        || rest.len() % 2 != 0
                    {
                        return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
                    }
                    for pair in rest.rchunks_exact(2) {
                        let [operator, term] = [pair[0], pair[1]];
                        if self.types.declarations.tree.production(operator)?
                            != Production::AffineAddOp
                            || self.types.declarations.tree.production(term)?
                                != Production::AffineTerm
                        {
                            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
                        }
                        let [token] = self
                            .types
                            .declarations
                            .tree
                            .direct_token_indices(operator)?
                        else {
                            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
                        };
                        let subtract = match self.types.declarations.tree.token_bytes(*token)? {
                            b"+" => false,
                            b"-" => true,
                            _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
                        };
                        pending.push(Formation::Add { node, subtract });
                        pending.push(Formation::Term(term));
                    }
                    pending.push(Formation::Term(first));
                }
                Formation::Term(node) => {
                    let factors = self
                        .types
                        .declarations
                        .tree
                        .children_with(node, Production::AffineFactor)?;
                    match factors.as_slice() {
                        [factor] => pending.push(Formation::Factor(*factor)),
                        [left, right] => {
                            pending.push(Formation::Multiply(node));
                            pending.push(Formation::Factor(*right));
                            pending.push(Formation::Factor(*left));
                        }
                        _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
                    }
                }
                Formation::Factor(node) => {
                    if let Some(nested) = self
                        .types
                        .declarations
                        .tree
                        .first_child_with(node, Production::AffineExpr)?
                    {
                        pending.push(Formation::Group);
                        pending.push(Formation::Expression(nested));
                    } else {
                        values.push(self.check_affine_factor(
                            context,
                            node,
                            bindings,
                            allowed_values,
                            loop_depth,
                            owner,
                        )?);
                    }
                }
                Formation::Group => {
                    // Parentheses never make their child a direct literal.
                    values
                        .last_mut()
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?
                        .1 = None;
                }
                Formation::Add { node, subtract } => {
                    let (right, _) = values
                        .pop()
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    let (left, _) = values
                        .pop()
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    let kind = if subtract {
                        CheckedAffineExpressionKind::Subtract(Box::new(left), Box::new(right))
                    } else {
                        CheckedAffineExpressionKind::Add(Box::new(left), Box::new(right))
                    };
                    values.push((
                        CheckedAffineExpression {
                            node_path: self.types.declarations.tree.path(node)?.clone(),
                            kind,
                        },
                        None,
                    ));
                }
                Formation::Multiply(node) => {
                    let (right, right_literal) = values
                        .pop()
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    let (left, left_literal) = values
                        .pop()
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    let (constant, constant_ty, value) = match (left_literal, right_literal) {
                        (Some((constant, ty)), _) => (constant, ty, right),
                        (None, Some((constant, ty))) => (constant, ty, left),
                        (None, None) => {
                            return self.types.declarations.invalid_affine_proof(
                                owner,
                                node,
                                "an affine multiplication has no direct integer-literal operand",
                                "multiply one affine factor by a directly written integer literal",
                            );
                        }
                    };
                    values.push((
                        CheckedAffineExpression {
                            node_path: self.types.declarations.tree.path(node)?.clone(),
                            kind: CheckedAffineExpressionKind::MultiplyByConstant {
                                constant,
                                constant_ty,
                                value: Box::new(value),
                            },
                        },
                        None,
                    ));
                }
            }
        }
        let (expression, _) = values
            .pop()
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if !values.is_empty() {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        Ok(expression)
    }

    fn check_affine_factor(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
    ) -> Result<(CheckedAffineExpression, Option<(i128, IntegerType)>), CheckStop> {
        // [GRAM-4, MSR-5] the factor production is shared with a contract
        // clause and carries an `atom`, a `call`, a `construct`, or a
        // parenthesized expression. [INV-1] admits an `atom` only as one
        // bare IDENT place, one integer literal, or one measure member;
        // every other atom shape, and a `construct`, is a rule rejection
        // at this factor and not a parse rejection.
        if let Some(atom) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Atom)?
        {
            return self.check_affine_atom(
                context,
                node,
                atom,
                bindings,
                allowed_values,
                loop_depth,
                owner,
            );
        }
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Call)?
            .is_some_and(|call| {
                self.types
                    .declarations
                    .tree
                    .is_constructor_call(call)
                    .unwrap_or(false)
            })
        {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor is a construction",
                "use only integer literals, live own integer locals, and measure formers",
            );
        }

        // Calls share the grammar but have no admitted affine form [INV-1].
        // Their rejection is owned by this proof position.
        if let Some(call) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Call)?
        {
            let expression = self.check_affine_measure(
                context,
                call,
                bindings,
                allowed_values,
                loop_depth,
                owner,
            )?;
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind: CheckedAffineExpressionKind::Measure(Box::new(expression)),
                },
                None,
            ));
        }

        Err(SemanticCompilerFailure::InvalidCanonicalTree.into())
    }

    /// [INV-1] the admitted atoms: a bare IDENT place, an integer literal,
    /// or a measure member over an admitted measure place.
    #[allow(clippy::too_many_arguments)]
    fn check_affine_atom(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        atom: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
    ) -> Result<(CheckedAffineExpression, Option<(i128, IntegerType)>), CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        if let Some(literal) = self
            .types
            .declarations
            .tree
            .direct_token_with(atom, crate::syntax::terminal::TerminalPredicate::Literal)?
        {
            let bytes = self.types.declarations.tree.token_bytes(literal)?;
            if crate::syntax::terminal::is_generic_numeric_literal(bytes) {
                return self.types.declarations.invalid_affine_proof(
                    owner,
                    node,
                    "an affine literal does not have a closed integer type",
                    "write a concrete integer suffix such as `_u64` on every affine literal",
                );
            }
            let CheckedValue::Integer { ty, bits } =
                self.types.declarations.parse_literal(node, literal)?
            else {
                return self.types.declarations.invalid_affine_proof(
                    owner,
                    node,
                    "an affine factor is not an integer literal",
                    "use only integer literals and live own integer locals",
                );
            };
            let value = affine_integer_value(ty, bits);
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind: CheckedAffineExpressionKind::Constant { value, ty },
                },
                Some((value, ty)),
            ));
        }

        let Some(place) = self
            .types
            .declarations
            .tree
            .first_child_with(atom, Production::Place)?
        else {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor is a borrow rather than a value",
                "use only integer literals, live own integer locals, and measure formers",
            );
        };
        if self
            .types
            .declarations
            .tree
            .has_fixed(atom, crate::syntax::terminal::FixedTerminal::Move)?
        {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor consumes the value it reads",
                "read the live own integer local without `move`",
            );
        }
        let suffixes = self
            .types
            .declarations
            .tree
            .children_with(place, Production::Psuffix)?;
        let pbase = self
            .types
            .declarations
            .tree
            .first_child_with(place, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        // [INV-1] a measure place's root resolves in the same context a bare
        // IDENT does, except that it names a live own-mode value of measured
        // type *or a live reference whose referent is reached through*
        // `^` [REF-1, TYPE-7], which is how section 16's example writes
        // `p^.len`. A bare `p^` naming no measure is still no
        // affine atom, and the refusal for it stands below.
        let dereferenced = self.types.declarations.tree.place_has_dereference(place)?;
        // [INV-1, OP-15] one `place` formed from an admitted measure place by
        // one measure-member `psuffix`. The relation evaluates nothing and
        // reads no storage, so the factor reaches the resolved place and the
        // measure row and stops there: no access, no effect, and no goal.
        // [MSR-1, TYPE-10] `p.pages.len` of a `Paged` is a measure term whose
        // place is `p` itself: `pages` is a selector, not a member, so the
        // prefix it follows is the measured place.
        if suffixes.len() >= 2
            && self
                .types
                .declarations
                .tree
                .source_spelling(suffixes[suffixes.len() - 2])?
                == ".pages"
            && self
                .types
                .declarations
                .tree
                .source_spelling(suffixes[suffixes.len() - 1])?
                == ".len"
        {
            let base = &suffixes[..suffixes.len() - 2];
            if let Some(SelectedPlaceType::Value(CheckedType::Window {
                shape: WindowShape::Paged,
                ..
            })) = self.types.place_prefix_selected_kind(
                check_context,
                place,
                base,
                bindings,
                owner.value_role(),
            )? {
                let (expression, declaration) = self.check_proof_measure_place(
                    context,
                    place,
                    atom,
                    base,
                    CheckedMeasure::Pages,
                    bindings,
                    loop_depth,
                    owner.value_role(),
                    RequiredReferent::IndexableStorage,
                )?;
                if let Some(declaration) = declaration
                    && !allowed_values.contains(&declaration)
                {
                    return self.types.declarations.invalid_affine_proof(
                        owner,
                        node,
                        "an affine relation reads a value outside its admitted entry state",
                        "measure a value that exists before this proof point",
                    );
                }
                self.admit_measure_offsets(node, place, owner)?;
                return Ok((
                    CheckedAffineExpression {
                        node_path: self.types.declarations.tree.path(node)?.clone(),
                        kind: CheckedAffineExpressionKind::Measure(Box::new(expression)),
                    },
                    None,
                ));
            }
        }
        // [TYPE-10] a trailing measure spelling over a prefix of unmeasured
        // type is an ordinary source field, judged with the other fields
        // below.
        let mut trailing_measure = self.types.declarations.trailing_measure_member(&suffixes)?;
        let mut unmeasured_member = false;
        if trailing_measure.is_some()
            && let Some(SelectedPlaceType::Value(ty)) = self.types.place_prefix_selected_kind(
                check_context,
                place,
                &suffixes[..suffixes.len() - 1],
                bindings,
                owner.value_role(),
            )?
            && ty.measured().is_none()
        {
            trailing_measure = None;
            unmeasured_member = true;
        }
        if let Some(measure) = trailing_measure {
            let base = &suffixes[..suffixes.len() - 1];
            let (expression, declaration) = self.check_proof_measure_place(
                context,
                place,
                atom,
                base,
                measure,
                bindings,
                loop_depth,
                owner.value_role(),
                RequiredReferent::MeasuredStorage,
            )?;
            // [INV-1] the place resolves in the same context an IDENT does,
            // and its root is one of the values that context admits.
            if let Some(declaration) = declaration
                && !allowed_values.contains(&declaration)
            {
                return self.types.declarations.invalid_affine_proof(
                    owner,
                    node,
                    "an affine relation reads a value outside its admitted entry state",
                    "measure a value that exists before this proof point",
                );
            }
            self.admit_measure_offsets(node, place, owner)?;
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind: CheckedAffineExpressionKind::Measure(Box::new(expression)),
                },
                None,
            ));
        }
        // [INV-1, ENT-6] a tracked field place: a binding, its `^` exactly
        // when it is a reference, and field selections ending at an integer
        // field. The flow carries one current image for that place, as it
        // does for a measure, so the factor reads that image and evaluates
        // nothing.
        if let Some((declaration, expression)) =
            self.tracked_field_factor(check_context, place, bindings, owner.value_role())?
        {
            if !allowed_values.contains(&declaration) {
                return self.types.declarations.invalid_affine_proof(
                    owner,
                    node,
                    "an affine relation reads a value outside its admitted entry state",
                    "read a field of a value that exists before this proof point",
                );
            }
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind: CheckedAffineExpressionKind::Field(Box::new(expression)),
                },
                None,
            ));
        }
        if dereferenced && !unmeasured_member {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor reads a referent that is not a measure",
                "read one measure member of the dereferenced place, or bind the integer value with a `let` and use that binding",
            );
        }
        if !suffixes.is_empty() {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor selects a field or an element of a place",
                "bind the integer value with a `let` and use that binding",
            );
        }

        let usage = self
            .types
            .declarations
            .use_at(check_context, pbase, owner.value_role())?;
        let ResolvedTarget::Source { declaration, class } = usage.target() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        // [MSR-6] an in-scope const generic is a value wherever a named const
        // is, and [INV-1]'s affine atom is one of those positions: it is a
        // constant of [ENT-2] clause (c) rather than a tracked place, so it
        // needs no liveness and no entry state. A concrete instance reads the
        // mathematical constant [FN-2] fixed for it; the one source-canonical
        // symbolic instance keeps the declaration-anchored constant term.
        if class == DeclarationClass::ConstGeneric {
            let ty = self.types.const_generic_type(declaration)?;
            let kind = match function.substitution.const_argument(declaration) {
                Some(crate::semantic::CheckedConst::Value(value)) => {
                    CheckedAffineExpressionKind::Constant {
                        value: i128::from(value),
                        ty,
                    }
                }
                // [FN-2] a const parameter this instance's caller supplied
                // from a const parameter of its own is that caller's
                // parameter here, exactly as it is in every other position
                // this instance reads it.
                Some(crate::semantic::CheckedConst::Parameter(supplied)) => {
                    CheckedAffineExpressionKind::ConstGeneric {
                        declaration: supplied,
                        ty,
                        name: self.types.declarations.declaration_spelling(supplied)?,
                    }
                }
                _ => CheckedAffineExpressionKind::ConstGeneric {
                    declaration,
                    ty,
                    name: self.types.declarations.declaration_spelling(declaration)?,
                },
            };
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind,
                },
                // A const generic is not an integer literal, so it never
                // supplies [INV-1]'s one admitted non-unit multiplier.
                None,
            ));
        }
        // A named integer const denotes one closed value, so it folds to the
        // constant it is. It reads the same in a relation as it does in the
        // body, which is the whole reason to admit it: a limit written once is
        // stated once. [MSR-6] a const generic above stays symbolic because it
        // has no closed value at the source-canonical instance; a named const
        // always has one.
        if class == DeclarationClass::NamedConst {
            let (value, ty) = self.types.affine_named_const(declaration, node, owner)?;
            return Ok((
                CheckedAffineExpression {
                    node_path: self.types.declarations.tree.path(node)?.clone(),
                    kind: CheckedAffineExpressionKind::Constant { value, ty },
                },
                Some((value, ty)),
            ));
        }
        if class != DeclarationClass::Value {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        if !allowed_values.contains(&declaration) {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine relation reads a value outside its admitted entry state",
                "use a live integer that exists before this proof point",
            );
        }
        let local = bindings
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if !local.live {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine relation reads a moved local value",
                "use a live own integer local",
            );
        }
        let CheckedType::Integer(ty) = local.ty else {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine local does not have a closed integer type",
                "use only live own integer locals",
            );
        };
        if local.mode != CheckedMode::Own {
            return self.types.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine local is a borrow holder rather than an own integer value",
                "bind the integer value and reference that own binding",
            );
        }
        Ok((
            CheckedAffineExpression {
                node_path: self.types.declarations.tree.path(node)?.clone(),
                kind: CheckedAffineExpressionKind::Local {
                    binding: local.binding,
                    ty,
                },
            },
            None,
        ))
    }

    /// [ENT-2, MSR-1] under the active rules an offset of the measured
    /// `place` is a tracked place or a constant, so one written with a
    /// subscript of its own makes the factor no measure term and rejects it.
    /// An offset that is a measure without a subscript is admitted; the flow
    /// has no value for it, and the relation stops as unsupported. The
    /// draft's rules admit both [REL-2].
    fn admit_measure_offsets(&self, factor: NodeId, place: NodeId, owner: AffineProofOwner) -> Result<(), CheckStop> {
        let declarations = &self.types.declarations;
        if declarations.rule_set() != crate::RuleSet::Active {
            return Ok(());
        }
        let tree = &declarations.tree;
        for suffix in tree.children_with(place, Production::Psuffix)? {
            let Some(offset) = tree.subscript_offset(suffix)? else {
                continue;
            };
            let Some(selected) = tree.first_child_with(offset, Production::Place)? else {
                continue;
            };
            for step in tree.children_with(selected, Production::Psuffix)? {
                if tree.subscript_offset(step)?.is_some() {
                    return declarations.invalid_affine_proof(
                        owner,
                        factor,
                        "an affine factor measures a place whose subscript is itself read below a subscript",
                        super::super::repairs::NESTED_MEASURE_OFFSET,
                    );
                }
            }
        }
        Ok(())
    }

    /// Resolves a call's callee for its affine-factor rejection [INV-1].
    fn check_affine_measure(
        &mut self,
        context: FunctionContext<'_, '_>,
        call: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        loop_depth: usize,
        owner: AffineProofOwner,
    ) -> Result<CheckedExpression, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let callee = self
            .types
            .declarations
            .tree
            .first_child_with(call, Production::Callee)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let usage = self.types.declarations.use_at_roles(
            check_context,
            callee,
            &[
                LexicalUseRole::IdentifierCallee,
                LexicalUseRole::OperationCallee,
            ],
        );
        let Ok(usage) = usage else {
            return self.types.declarations.invalid_affine_proof(
                owner,
                call,
                "an affine factor calls something other than a measure former",
                "write P.len, P.cap or P.head over a measured place",
            );
        };
        let ResolvedTarget::Operation(operation) = usage.target() else {
            return self.types.declarations.invalid_affine_proof(
                owner,
                call,
                "an affine factor calls something other than a measure former",
                "write P.len, P.cap or P.head over a measured place",
            );
        };
        let spelling = crate::operation_family_spelling(operation)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let Some(measure) = super::super::expressions::calls::measure_former(spelling) else {
            return self.types.declarations.invalid_affine_proof(
                owner,
                call,
                "an affine factor calls something other than a measure former",
                "write P.len, P.cap or P.head over a measured place",
            );
        };
        self.types
            .declarations
            .reject_named_operation_arguments(call, spelling)?;
        self.types
            .declarations
            .reject_written_operation_type_argument(call)?;
        let atoms = self.types.declarations.operation_atoms(call, 1)?;
        // [INV-1, MSR-1] a subscript inside the measured place is an ordinary
        // [OP-4] occurrence and its offset an ordinary operand, so it is
        // formed under the enclosing concrete instance and at the enclosing
        // loop depth — the same premise set the same place has anywhere else.
        let place = self.check_indexed_atom_place(context, atoms[0], bindings, loop_depth)?;
        // [INV-1] the place resolves in the same context an IDENT does, and
        // its root is one of the values that context admits.
        if let Some(declaration) = place.root_declaration()
            && !allowed_values.contains(&declaration)
        {
            return self.types.declarations.invalid_affine_proof(
                owner,
                atoms[0],
                "an affine relation reads a value outside its admitted entry state",
                "measure a value that exists before this proof point",
            );
        }
        self.types
            .measure_of_indexed_place(measure, place, atoms[0])
    }
}

const fn affine_integer_value(ty: IntegerType, bits: u64) -> i128 {
    let value = bits as i128;
    if ty.signed() {
        let width = ty.width() as u32;
        let sign_bit = 1_u64 << (width - 1);
        if bits & sign_bit != 0 {
            return value - (1_i128 << width);
        }
    }
    value
}

enum AffineConversion<'expression> {
    Visit(&'expression CheckedAffineExpression),
    Add,
    Subtract,
    MultiplyByConstant(i128),
}

/// Erases source-only paths and integer-type annotations while preserving the
/// exact expression tree consumed by the single affine formation core.
///
/// The term identities here are local to this formation check, which decides
/// only whether the written relation's arithmetic fits the fixed [INV-1]
/// ceilings. A binding takes its own ordinal; a measure factor [MSR-1] takes
/// one from the top of the same space, in the order the walk reaches distinct
/// factors, because the checker has no [ENT-2] term registry at this point and
/// the flow builds the real images itself.
fn checked_affine_expression(source: &CheckedAffineExpression) -> Option<AffineExpression> {
    let mut pending = vec![AffineConversion::Visit(source)];
    let mut values = Vec::new();
    // [INV-1] the factor shapes with no checker-visible term identity: a
    // measure former's place or a tracked field place, compared by their
    // checked read, and a const generic at the symbolic instance. They share
    // one descending index block so no two of them collide and none collides
    // with a binding's own ascending index.
    enum Opaque<'expression> {
        Measure(&'expression CheckedExpression),
        ConstGeneric(DeclarationId),
    }
    let mut opaques: Vec<Opaque<'_>> = Vec::new();
    while let Some(next) = pending.pop() {
        match next {
            AffineConversion::Visit(expression) => match &expression.kind {
                CheckedAffineExpressionKind::Constant { value, ty: _ } => {
                    values.push(AffineExpression::Constant(*value));
                }
                CheckedAffineExpressionKind::Local { binding, ty: _ } => {
                    values.push(AffineExpression::Term(AffineTermId::from_index(binding.0)));
                }
                CheckedAffineExpressionKind::Measure(measure)
                | CheckedAffineExpressionKind::Field(measure) => {
                    let index = opaques
                        .iter()
                        .position(|seen| {
                            matches!(seen, Opaque::Measure(other) if *other == measure.as_ref())
                        })
                        .unwrap_or_else(|| {
                            opaques.push(Opaque::Measure(measure.as_ref()));
                            opaques.len() - 1
                        });
                    let index = u32::MAX.checked_sub(u32::try_from(index).ok()?)?;
                    values.push(AffineExpression::Term(AffineTermId::from_index(index)));
                }
                CheckedAffineExpressionKind::ConstGeneric { declaration, .. } => {
                    let index = opaques
                        .iter()
                        .position(|seen| {
                            matches!(seen, Opaque::ConstGeneric(other) if other == declaration)
                        })
                        .unwrap_or_else(|| {
                            opaques.push(Opaque::ConstGeneric(*declaration));
                            opaques.len() - 1
                        });
                    let index = u32::MAX.checked_sub(u32::try_from(index).ok()?)?;
                    values.push(AffineExpression::Term(AffineTermId::from_index(index)));
                }
                CheckedAffineExpressionKind::Add(left, right) => {
                    pending.push(AffineConversion::Add);
                    pending.push(AffineConversion::Visit(right));
                    pending.push(AffineConversion::Visit(left));
                }
                CheckedAffineExpressionKind::Subtract(left, right) => {
                    pending.push(AffineConversion::Subtract);
                    pending.push(AffineConversion::Visit(right));
                    pending.push(AffineConversion::Visit(left));
                }
                CheckedAffineExpressionKind::MultiplyByConstant {
                    constant,
                    constant_ty: _,
                    value,
                } => {
                    pending.push(AffineConversion::MultiplyByConstant(*constant));
                    pending.push(AffineConversion::Visit(value));
                }
            },
            AffineConversion::Add => {
                let right = values.pop()?;
                let left = values.pop()?;
                values.push(AffineExpression::Add(Box::new(left), Box::new(right)));
            }
            AffineConversion::Subtract => {
                let right = values.pop()?;
                let left = values.pop()?;
                values.push(AffineExpression::Subtract(Box::new(left), Box::new(right)));
            }
            AffineConversion::MultiplyByConstant(constant) => {
                let value = values.pop()?;
                values.push(AffineExpression::MultiplyByConstant {
                    constant,
                    value: Box::new(value),
                });
            }
        }
    }
    let result = values.pop()?;
    values.is_empty().then_some(result)
}

impl<'unit> DeclarationInventory<'unit> {
    /// [INV-1] the `compare_op` between the two affine expressions selects
    /// the proof-domain relation: the four ordered symbols normalize to one
    /// bounded `<=`, `==` in an invariant target normalizes to the bound pair
    /// `a-b <= 0` and `b-a <= 0`, and disequality is no relation here.
    ///
    /// `==` is admitted in a `header_invariant` and an `invariant_stmt` and
    /// refused in a `use_premise`, which adds one normalized premise into one
    /// sum [PRF-1]; the owning position selects which rule the refusal cites.
    fn ordered_relation_normalization(
        &self,
        owner: AffineProofOwner,
        node: NodeId,
    ) -> Result<OrderedRelationNormalization, CheckStop> {
        let operator = self
            .tree
            .first_child_with(node, Production::CompareOp)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let [relation_token] = self.tree.direct_token_indices(operator)? else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let normalization = match self.tree.token_bytes(*relation_token)? {
            b"<=" => OrderedRelationNormalization {
                reverse: false,
                bound: 0,
                equality: false,
            },
            b"<" => OrderedRelationNormalization {
                reverse: false,
                bound: -1,
                equality: false,
            },
            b">=" => OrderedRelationNormalization {
                reverse: true,
                bound: 0,
                equality: false,
            },
            b">" => OrderedRelationNormalization {
                reverse: true,
                bound: -1,
                equality: false,
            },
            b"==" if matches!(owner, AffineProofOwner::InvariantTarget) => {
                OrderedRelationNormalization {
                    reverse: false,
                    bound: 0,
                    equality: true,
                }
            }
            b"==" => {
                return self.invalid_affine_proof(
                    owner,
                    node,
                    "a certificate premise is one inequality, and equality is a bound pair",
                    "write `<=`, `<`, `>=`, or `>` in a `use` premise, and state the two bounds as two premises",
                );
            }
            _ => {
                return self.invalid_affine_proof(
                    owner,
                    node,
                    "the invariant relation is not an admitted ordered integer relation",
                    "write `<=`, `<`, `>=`, `>`, or `==` between the two affine expressions; disequality is not an invariant relation",
                );
            }
        };
        Ok(normalization)
    }
    fn validate_affine_relation(
        &self,
        node: NodeId,
        relation: &CheckedAffineRelation,
        owner: AffineProofOwner,
    ) -> Result<(), CheckStop> {
        let affine_left = checked_affine_expression(&relation.left)
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let affine_right = checked_affine_expression(&relation.right)
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let mut affine_check = AffineCheckState::new();
        match normalize_bounded_less_equal(
            &affine_left,
            &affine_right,
            relation.bound,
            &mut affine_check,
        )
        .map(drop)
        {
            Ok(()) => {}
            Err(AffineCheckError::ArithmeticOverflow) => {
                return self.invalid_affine_proof(
                    owner,
                    node,
                    "the affine coefficients or accumulated constant arithmetic overflow i128",
                    "reduce the affine coefficients and constants until every formation step fits i128",
                );
            }
            Err(AffineCheckError::LimitExceeded(_)) => {
                return self.invalid_affine_proof(
                    owner,
                    node,
                    "the affine relation exceeds the checker's fixed formation capacity",
                    "split the relation into smaller named local invariants",
                );
            }
            Err(_) => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        }
        Ok(())
    }
    fn invalid_affine_proof<ResultValue>(
        &self,
        owner: AffineProofOwner,
        node: NodeId,
        reason: &'static str,
        mechanical_fix: &'static str,
    ) -> Result<ResultValue, CheckStop> {
        match owner {
            AffineProofOwner::InvariantTarget => {
                self.invalid_invariant(node, reason, mechanical_fix)
            }
            AffineProofOwner::ProofUse => self.issue_node(
                SemanticRule::Prf1,
                node,
                SemanticIssueKind::InvalidSourceProof {
                    reason,
                    mechanical_fix,
                },
            ),
        }
    }
}

impl<'unit> TypeContext<'unit> {
    /// Reads the optional multiplicity on one `use`.
    ///
    /// [GRAM-4] spells it `N times` before the premise, and the two forms it
    /// admits are checked here. A bare decimal is a proof-domain integer: the
    /// lexer classifies `[0-9]+` as `digits` and a typed runtime literal is a
    /// different terminal, which keeps the written multiplicity independent of
    /// machine integer types. A name is a live own local of unsigned integer
    /// type, so a written multiplicity is never negative by construction.
    /// Omission is the canonical spelling of one, and an explicit `1 times`
    /// is rejected.
    fn invariant_use_multiplicity(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<CheckedProofMultiplicity, CheckStop> {
        let Some(token) = self
            .declarations
            .tree
            .direct_token_with(node, crate::syntax::terminal::TerminalPredicate::Digits)?
        else {
            return self.invariant_use_value_multiplicity(check_context, node, bindings);
        };
        let bytes = self.declarations.tree.token_bytes(token)?;
        if bytes == b"0" {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplier is zero",
                "write a positive bare-decimal multiplier, or omit it when it is one",
            );
        }
        if bytes == b"1" {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "an explicitly written use multiplier one is not canonical",
                "omit `1 *` from this use",
            );
        }
        if bytes.len() > 1 && bytes.first() == Some(&b'0') {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplier is not in canonical decimal form",
                "remove leading zeroes from the positive bare-decimal multiplier",
            );
        }
        let Some(factor) = std::str::from_utf8(bytes)
            .ok()
            .and_then(|digits| digits.parse::<i128>().ok())
        else {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplier exceeds the positive i128 proof domain",
                "write a positive bare-decimal multiplier no greater than 170141183460469231731687303715884105727",
            );
        };
        Ok(CheckedProofMultiplicity::Literal(factor))
    }
    /// The named form of the multiplicity, `use n times X;`.
    ///
    /// A `proof_use` owns at most one direct IDENT and it is exactly this
    /// multiplicity, because the premise it cites is a `use_premise` node of
    /// its own. The value must be readable where the certificate is checked
    /// and unsigned: nonnegativity is what makes scaling a premise sound, and
    /// taking it from the written type keeps it structural.
    fn invariant_use_value_multiplicity(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<CheckedProofMultiplicity, CheckStop> {
        if self.declarations.tree.direct_identifiers(node)?.is_empty() {
            return Ok(CheckedProofMultiplicity::Literal(1));
        }
        let usage = self
            .declarations
            .use_at(check_context, node, LexicalUseRole::ProofValue)?;
        if let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::NamedConst,
        } = usage.target()
        {
            let (value, ty) =
                self.affine_named_const(declaration, node, AffineProofOwner::ProofUse)?;
            if ty.signed() || value < 1 {
                return self.declarations.invalid_affine_proof(
                    AffineProofOwner::ProofUse,
                    node,
                    "a named use multiplicity is not a positive unsigned integer",
                    "name a live own unsigned integer local, or write a positive bare decimal",
                );
            }
            return Ok(CheckedProofMultiplicity::Literal(value));
        }
        let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::Value,
        } = usage.target()
        else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let local = bindings
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if !local.live || local.mode != CheckedMode::Own {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplicity reads a moved or borrowed local",
                "name a live own unsigned integer local",
            );
        }
        let CheckedType::Integer(ty) = local.ty else {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplicity does not have a closed integer type",
                "name a live own unsigned integer local",
            );
        };
        if ty.signed() {
            return self.declarations.invalid_affine_proof(
                AffineProofOwner::ProofUse,
                node,
                "a use multiplicity is a signed integer, which may scale a premise by a negative number",
                "name an unsigned integer local, or convert the value to an unsigned type before the invariant",
            );
        }
        Ok(CheckedProofMultiplicity::Value {
            binding: local.binding,
            ty,
        })
    }
    /// The closed integer value of one named const named by a proof relation.
    ///
    /// A const-generic parameter is symbolic rather than closed, so it is not
    /// this: [MSR-6] admits it above as an affine atom of its own instead of
    /// folding it to a number here.
    fn affine_named_const(
        &self,
        declaration: DeclarationId,
        node: NodeId,
        owner: AffineProofOwner,
    ) -> Result<(i128, IntegerType), CheckStop> {
        let Some(constant) = self.constants.get(&declaration).copied() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let constant = self.constant(constant)?;
        let CheckedValue::Integer { ty, bits } = &constant.value else {
            return self.declarations.invalid_affine_proof(
                owner,
                node,
                "an affine factor names a const that is not an integer",
                "name an integer const, an integer literal, or a live own integer local",
            );
        };
        Ok((affine_integer_value(*ty, *bits), *ty))
    }
}
