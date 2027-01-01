//! The environment the relation formation of `kernel::relation` [REL-1] asks
//! about a declaration, a type or a place, and the judgment of each written
//! relation: a requirement, a postcondition, an invariant or a certificate's
//! step.
//!
//! Each formed relation is kept in the unit's contract table, which the
//! derivation's sources read. A form the rules do not admit is rejected here
//! [REL-5], by the rule this specification defines first where several reject
//! one node [DIAG-4]; what a formed relation reads is then found accessible,
//! live and valid.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::PoisonError;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, is_generic_numeric_literal};
use crate::syntax::views::{PlaceSuffix, SyntaxView, TruthOperation};
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
};

use super::super::constant_conversion::integer_value;
use super::super::goal::{GoalOperation, widening_integer_conversion};
use super::super::kernel::certificate::written::{TypeInvariantName, WrittenCertificate};
use super::super::kernel::number::Num;
use super::super::kernel::relation::{
    Arguments, CallForm, DomainSide, Env, FormationFailure, Formed, Literal, Name, Oversized,
    Parts, Read, ReadWhole, Refusal, Root, Selected, SelectedRow, Site, StepForm, Sum, Unanswered,
    Untyped, Version, WrittenComparison, WrittenText, form_atoms, form_with_text, value_failure,
    written_comparison,
};
use super::super::kernel::sources::contracts::{ClauseKind, Contract};
use super::super::kernel::state::truth_tag;
use super::super::model::{
    CheckedConst, CheckedConversionMode, CheckedIntegerErrorClass, CheckedMeasure, CheckedMode,
    CheckedNominalKind, CheckedNumericType, CheckedType, CheckedValue, ConstOperation, FloatType,
    IntegerType, MeasureCell, NominalId, WindowShape,
};
use super::super::postcondition::{CheckedPostconditionSelector, PayloadRoute};
use super::super::{
    RelationPlace, SemanticCompilerFailure, SemanticIssueKind, SemanticLocation, SemanticRule,
};
use super::expressions::calls::{conversion_mode, named_float_operation, named_integer_operation};
use super::generics::{GenericParameter, GenericSubstitution};
use super::repairs::writer_references;
use super::{
    CheckContext, CheckStop, Checker, DeclarationInventory, FunctionContext, FunctionSignature,
    LocalBinding, PreludeType, TypeContext,
};

/// A root or a selection a relation writes, which rules outside the relation
/// formation judge: the formation itself asks only whether it has a value.
#[derive(Clone, Debug)]
enum Met {
    /// A binding the place `place` starts at [OWN-17].
    Root {
        place: NodeId,
        declaration: DeclarationId,
    },
    /// The referent of the last root [REF-2].
    Referent,
    /// A field the suffix `suffix` selects, a variant's where `variant` gives
    /// its position [MOD-5].
    Field {
        suffix: NodeId,
        nominal: NominalId,
        variant: Option<usize>,
        field: usize,
        name: String,
    },
}

/// Whether an application of `row` is a value for every operand: an exact row
/// has a domain [OP-17], an exact conversion's holds of every operand only
/// where every source value converts, and an element read has a bound of its
/// own.
fn admits_row(row: &GoalOperation) -> bool {
    match row {
        GoalOperation::Integer { operation, .. } => !operation.is_exact(),
        GoalOperation::NumericConversion {
            mode: CheckedConversionMode::Exact,
            source,
            destination,
        } => source.converts_totally_to(*destination),
        GoalOperation::Float { .. }
        | GoalOperation::NumericConversion { .. }
        | GoalOperation::Reinterpret { .. }
        | GoalOperation::ContainerMeasure { .. } => true,
    }
}

/// One clause or definition whose reads are judged, at `node`.
#[derive(Clone, Copy)]
struct Judged<'site> {
    check_context: &'site CheckContext<'site>,
    bindings: Option<&'site HashMap<DeclarationId, LocalBinding>>,
    node: NodeId,
}

/// What a written relation gives at one instance of its declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Relation {
    /// It is formed. `recorded` says that each read it owes has an obligation
    /// record: a range clause's reads have none, and neither has a payload
    /// selection [REL-4].
    Stated { recorded: bool },
    /// A concrete instance's types do not admit it: it is owed nowhere and
    /// holds nowhere [REL-3].
    Inactive,
}

/// The environment of a contract definition read at `site`.
fn definition_site<'site>(
    context: FunctionContext<'site, 'site>,
    bindings: &'site HashMap<DeclarationId, LocalBinding>,
    site: Site,
) -> RelationSite<'site> {
    RelationSite {
        site,
        check_context: context.check_context,
        function: Some(context.function),
        bindings: Some(bindings),
        iterations: None,
        binder: None,
    }
}

/// What the site of one relation binds.
#[derive(Clone, Copy)]
pub(super) struct RelationSite<'site> {
    pub(super) site: Site,
    pub(super) check_context: &'site CheckContext<'site>,
    /// The function the relation belongs to; a type invariant has none.
    pub(super) function: Option<&'site FunctionSignature>,
    pub(super) bindings: Option<&'site HashMap<DeclarationId, LocalBinding>>,
    /// A type invariant's binder and what it selects: the invariant is a
    /// requirement of a function whose one parameter is the binder.
    pub(super) binder: Option<(DeclarationId, Selected)>,
    /// The two iteration names of a counted loop's separation certificate,
    /// `i` and `j` in order [PAR-3]: each reads as one iteration's binder.
    pub(super) iterations: Option<[DeclarationId; 2]>,
}

impl RelationSite<'_> {
    /// The struct whose invariant the site forms, the type its binder is a
    /// value of [REL-3]; `None` for a relation of a function.
    fn declaring(&self) -> Option<NominalId> {
        match (self.site, self.binder) {
            (
                Site::TypeInvariant,
                Some((
                    _,
                    Selected::Value(CheckedType::Nominal(nominal))
                    | Selected::Holder {
                        ty: CheckedType::Nominal(nominal),
                        ..
                    },
                )),
            ) => Some(nominal),
            _ => None,
        }
    }
}

/// The template of the struct or enum `nominal` is an instance of, by its
/// index, and the instance's arguments; `None` for a nominal the compiler
/// owns.
fn nominal_instance<'t>(
    types: &'t TypeContext<'_>,
    nominal: NominalId,
) -> Option<&'t (usize, GenericSubstitution)> {
    types
        .source_nominal_instances
        .get(nominal.0 as usize)?
        .as_ref()
}

/// The arguments of the instance `site` forms its relation at: the
/// function's, or those of the struct whose invariant it is.
fn substitution<'t>(
    types: &'t TypeContext<'_>,
    site: &RelationSite<'t>,
) -> Option<&'t GenericSubstitution> {
    match site.function {
        Some(function) => Some(&function.substitution),
        None => nominal_instance(types, site.declaring()?).map(|(_, substitution)| substitution),
    }
}

impl Checker<'_, '_> {
    /// Forms the relation written at `node`, keeps it in the unit's contract
    /// table and judges what it reads. A postcondition is kept under its
    /// `selector`, a range postcondition too.
    pub(super) fn form_relation(
        &mut self,
        site: RelationSite<'_>,
        node: NodeId,
        selector: Option<&CheckedPostconditionSelector>,
    ) -> Result<Relation, CheckStop> {
        let met = RefCell::default();
        let mut text = WrittenText::default();
        let formed = form_with_text(
            node,
            &Environment {
                types: &*self.types,
                site: &site,
                met: Some(&met),
            },
            &mut text,
        );
        let inactive = matches!(formed, Err(FormationFailure::Refused { .. }))
            && !self.at_symbolic_instance(&site);
        let recorded = self.keep_contract(&site, node, selector, (&formed, inactive), &text)?;
        #[cfg(test)]
        super::super::kernel::relation::recording::record(
            super::super::kernel::relation::recording::FormationRecord {
                site: site.site,
                spelling: relation_spelling(&self.types.declarations.tree, node),
                node: self.types.declarations.tree.path(node).ok().cloned(),
                new: formed.clone(),
                type_bound: text.type_bound,
            },
        );
        if inactive {
            return Ok(Relation::Inactive);
        }
        if let Err(failure) = formed {
            return Err(self.formation_stop(&site, &failure, text.oversized));
        }
        let judged = Judged {
            check_context: site.check_context,
            bindings: site.bindings,
            node,
        };
        self.judge_reads(judged, &met.into_inner())?;
        Ok(Relation::Stated { recorded })
    }

    /// Judges what the premise a certificate's step writes at `premise` reads:
    /// the comparison, or the values a named step writes [PRF-1, PRF-2]. The
    /// certificate's own judgment rejects a premise that does not form, after
    /// the rules defined before it.
    pub(super) fn judge_premise_reads(
        &mut self,
        site: RelationSite<'_>,
        premise: NodeId,
    ) -> Result<(), CheckStop> {
        let met = RefCell::default();
        let tree = &self.types.declarations.tree;
        let environment = Environment {
            types: &*self.types,
            site: &site,
            met: Some(&met),
        };
        let formed = match tree.first_child_with(premise, Production::AtomList)? {
            Some(list) => {
                form_atoms(&tree.children_with(list, Production::Atom)?, &environment).map(|_| ())
            }
            None => form_with_text(premise, &environment, &mut WrittenText::default()).map(|_| ()),
        };
        match formed {
            Ok(()) => {
                let judged = Judged {
                    check_context: site.check_context,
                    bindings: site.bindings,
                    node: premise,
                };
                self.judge_reads(judged, &met.into_inner())
            }
            Err(
                failure @ (FormationFailure::Stepless { .. } | FormationFailure::Preceded { .. }),
            ) => Err(self.formation_stop(&site, &failure, None)),
            Err(_) => Ok(()),
        }
    }

    /// Judges the contract definition written as `expression`: it has a value
    /// in a requirement or in a postcondition, the one place that reads a
    /// value at entry [MSR-3], and may read what it reads. One a concrete
    /// instance's types do not admit is inactive there, as is each clause that
    /// names it [REL-3].
    pub(super) fn judge_definition(
        &mut self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let mut failures = Vec::new();
        for site in [Site::Requires, Site::Ensures] {
            let (failure, met) =
                self.value_failure_in(definition_site(context, bindings, site), expression);
            let Some(failure) = failure else {
                let judged = Judged {
                    check_context: context.check_context,
                    bindings: Some(bindings),
                    node: expression,
                };
                return self.judge_reads(judged, &met);
            };
            failures.push(failure);
        }
        // A read at entry is refused in a requirement for the entry former, so
        // what else it lacks shows in a postcondition.
        let refused =
            |failure: &&FormationFailure| matches!(failure, FormationFailure::Refused { .. });
        let site = definition_site(context, bindings, Site::Requires);
        let Some(failure) = failures
            .iter()
            .find(|failure| !refused(failure))
            .or(failures.first())
        else {
            return Ok(());
        };
        let deferred = match failure {
            FormationFailure::Refused { reason, .. } => {
                // How a definition of too many nodes is made smaller is chosen
                // where a clause names it.
                *reason == Refusal::TooManyNodes || !self.at_symbolic_instance(&site)
            }
            _ => false,
        };
        if deferred {
            Ok(())
        } else {
            Err(self.formation_stop(&site, failure, None))
        }
    }

    /// Judges what the relation or definition at `judged.node` reads by the
    /// rules the relation formation does not ask, in source order: a binding
    /// a use has consumed [OWN-17], a reference that is no longer valid
    /// [REF-2], and a field the writing module has no access to [MOD-5]. What
    /// a name of a definition reads is judged at the definition.
    fn judge_reads(&mut self, judged: Judged<'_>, met: &[Met]) -> Result<(), CheckStop> {
        let mut root = None;
        for read in met {
            match read {
                Met::Root { place, declaration } => {
                    root = None;
                    if !self.types.declarations.below(judged.node, *place)? {
                        continue;
                    }
                    let Some(local) = judged
                        .bindings
                        .and_then(|bindings| bindings.get(declaration))
                    else {
                        continue;
                    };
                    self.types.declarations.require_live(local, *place)?;
                    root = Some((*place, local));
                }
                Met::Referent => {
                    let Some((place, local)) = root.take() else {
                        continue;
                    };
                    self.check_reference_valid(local, place)?;
                }
                Met::Field { .. } => self.judge_access(judged, read)?,
            }
        }
        Ok(())
    }

    fn judge_access(&self, judged: Judged<'_>, read: &Met) -> Result<(), CheckStop> {
        let Met::Field {
            suffix,
            nominal,
            variant,
            field,
            name,
        } = read
        else {
            return Ok(());
        };
        if !self.types.declarations.below(judged.node, *suffix)? {
            return Ok(());
        }
        self.types.reject_inaccessible_field(
            judged.check_context,
            *nominal,
            *variant,
            *field,
            name,
            *suffix,
        )
    }

    /// Keeps the certificate written after a local invariant of `function`
    /// in the unit's contract table [PRF-1].
    pub(super) fn keep_certificate(
        &self,
        function: crate::semantic::model::FunctionId,
        certificate: WrittenCertificate,
    ) {
        #[cfg(test)]
        super::super::kernel::certificate::recording::record_certificate(certificate.clone());
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_certificate(function, certificate);
    }

    /// Keeps a type invariant's name in the unit's contract table, for a
    /// named step's type lookup [PRF-2].
    pub(super) fn keep_invariant_name(&self, name: TypeInvariantName) {
        #[cfg(test)]
        super::super::kernel::certificate::recording::record_type_invariant(name.clone());
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_invariant_name(name);
    }

    /// Keeps the contract's or invariant's relation `formed`, formed at
    /// `node`, in the unit's contract table, keyed by `selector` where it is
    /// given: a function's under its id, a type invariant's under the type its
    /// binder is a value of [REL-3]. Of a function's relation that a concrete
    /// instance leaves `inactive` the table keeps the node alone, for a
    /// certificate's step that names it [PRF-1]; a type invariant's is kept
    /// and marked so, for the ordinals of the struct's others. The answer is
    /// whether the relation has obligation records.
    fn keep_contract(
        &self,
        site: &RelationSite<'_>,
        node: NodeId,
        selector: Option<&CheckedPostconditionSelector>,
        (formed, inactive): (&Result<Formed<Read>, FormationFailure>, bool),
        text: &WrittenText,
    ) -> Result<bool, CheckStop> {
        let tree = &self.types.declarations.tree;
        let key = match selector {
            Some(selector) => &selector.block,
            None => tree.path(node)?,
        };
        let mut contracts = self
            .types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if inactive && let Some(function) = site.function {
            contracts.add_inactive(function.id, key.clone());
            return Ok(false);
        }
        let range = self.is_range(node);
        let contract = Contract {
            node: key.clone(),
            route: selector
                .and_then(|selector| selector.route)
                .map(|route| route.tag),
            ordinal: selector.map_or(0, |selector| selector.ordinal),
            result_list: site
                .function
                .is_some_and(|function| function.result_list.is_some()),
            spelling: relation_spelling(tree, node),
            range,
            inactive,
            unrecorded: false,
            formed: formed.clone().map_err(|failure| format!("{failure:?}")),
            type_bound: text.type_bound.clone(),
            reads: text.reads.clone(),
            names: text.names.clone(),
            subscripts: text.subscripts.clone(),
            payloads: text.payloads.clone(),
        };
        let recorded = contract.recorded();
        let clause = match site.site {
            Site::Requires => ClauseKind::Requires,
            Site::Ensures => ClauseKind::Ensures,
            Site::HeaderInvariant => ClauseKind::HeaderInvariant,
            Site::LocalInvariant => ClauseKind::LocalInvariant,
            Site::TypeInvariant => {
                if let Some(nominal) = site.declaring() {
                    contracts.add_invariant(nominal, contract);
                }
                return Ok(recorded);
            }
        };
        if let Some(function) = site.function {
            contracts.add(function.id, clause, contract);
        }
        Ok(recorded)
    }

    /// Whether the relation at `node` is a range clause.
    fn is_range(&self, node: NodeId) -> bool {
        let tree = &self.types.declarations.tree;
        tree.production(node)
            .is_ok_and(|production| production == Production::RangeClause)
            || tree
                .first_child_with(node, Production::RangeClause)
                .is_ok_and(|range| range.is_some())
    }

    /// Whether the site judges its function, or a type invariant's struct, at
    /// the symbolic instance: no type parameter of it has an argument other
    /// than a type parameter, as at a nongeneric declaration or a generic
    /// template's own instance. A generic declaration's relation is formed at
    /// its symbolic instance, a value of a type parameter taken as an integer, and again at
    /// each concrete instance, where a form its use does not admit makes that
    /// instance inactive, owed nowhere and holding nowhere [REL-3]: a refusal
    /// there is no rejection.
    pub(super) fn at_symbolic_instance(&self, site: &RelationSite<'_>) -> bool {
        let types = &*self.types;
        let symbolic = |ty: CheckedType| {
            matches!(
                ty,
                CheckedType::Generic(_) | CheckedType::GenericInt(_) | CheckedType::GenericFloat(_)
            )
        };
        // A function parameter has no template of its own: its instance is its
        // interface's, whose every type argument its substitution binds.
        if let Some(formal) = site
            .function
            .filter(|function| function.formal_parameter.is_some())
        {
            return formal
                .substitution
                .bindings()
                .iter()
                .all(|(_, argument)| match argument {
                    super::generics::GenericArgument::Type(ty) => symbolic(*ty),
                    _ => true,
                });
        }
        let parameters = match (site.function, site.declaring()) {
            (Some(function), _) => types
                .templates_by_declaration
                .get(&function.declaration)
                .and_then(|index| types.function_templates.get(*index))
                .map(|template| &template.generic_parameters),
            (None, Some(nominal)) => nominal_instance(types, nominal)
                .and_then(|(template, _)| types.nominal_templates.get(*template))
                .map(|template| &template.generic_parameters),
            (None, None) => None,
        };
        let (Some(parameters), Some(substitution)) = (parameters, substitution(types, site)) else {
            return true;
        };
        parameters.iter().all(|parameter| match parameter {
            GenericParameter::Type { declaration, .. } => substitution
                .type_argument(*declaration)
                .is_none_or(symbolic),
            GenericParameter::Const { .. } | GenericParameter::Function { .. } => true,
        })
    }

    /// The rejection of the relation or definition of `site` that `failure`
    /// says is not formed: the rule the specification defines first of those
    /// that reject the smallest node whose condition fails [DIAG-4], which is
    /// [REL-5] where no earlier one does.
    fn formation_stop(
        &self,
        site: &RelationSite<'_>,
        failure: &FormationFailure,
        oversized: Option<Oversized>,
    ) -> CheckStop {
        let (node, reason, pending) = match failure {
            FormationFailure::Untyped { node, operand } => return self.untyped(node, *operand),
            FormationFailure::Stepless { node, base } => {
                return match self.stepless(site.check_context, node, *base) {
                    Ok(stop) | Err(stop) => stop,
                };
            }
            FormationFailure::Preceded { node, whole } => return self.implicit_read(node, *whole),
            FormationFailure::Malformed { .. } => {
                return SemanticCompilerFailure::InvalidCanonicalTree.into();
            }
            FormationFailure::Refused { node, reason } => (node, *reason, None),
            FormationFailure::Pending(read) => {
                let SemanticLocation::SourceNode(node, _) = &read.read;
                (node, Refusal::PendingSpawnResult, Some(read))
            }
        };
        let tree = &self.types.declarations.tree;
        let Some(refused) = tree.node_with_path(node) else {
            return SemanticCompilerFailure::InvalidCanonicalTree.into();
        };
        let place = match site.site {
            Site::Requires => RelationPlace::Requirement,
            Site::Ensures => RelationPlace::Postcondition,
            Site::TypeInvariant => RelationPlace::TypeInvariant,
            Site::HeaderInvariant => RelationPlace::LoopHeaderInvariant,
            Site::LocalInvariant => RelationPlace::LocalInvariant,
        };
        let mechanical_fix = match oversized {
            Some(form) => super::repairs::relation_too_large(form, place),
            None => Some(super::repairs::relation_not_formed(reason)),
        };
        self.types.declarations.issue_value(
            SemanticRule::Rel5,
            refused,
            SemanticIssueKind::RelationNotFormed {
                place,
                condition: reason.condition(),
                reason,
                form: relation_spelling(tree, refused),
                binding: pending.map(|read| read.binding.clone()),
                declared_at: pending.map(|read| read.declaration.clone()),
                join: pending.map(|read| read.join.clone()),
                mechanical_fix: mechanical_fix.map(str::to_owned),
            },
        )
    }

    /// The rejection of the step at `node`, which the value `base` its place
    /// has selected does not have: a range step's [REF-4], a referent step's
    /// [TYPE-7], a subscript's [OP-4], and else the one of what the member
    /// names [TYPE-5, TYPE-9, TYPE-10].
    fn stepless(
        &self,
        check_context: &CheckContext<'_>,
        node: &crate::NodePath,
        base: Selected,
    ) -> Result<CheckStop, CheckStop> {
        let types = &*self.types;
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        let at = types
            .declarations
            .tree
            .node_with_path(node)
            .ok_or(invalid)?;
        let step = types.declarations.tree.place_suffix(at)?;
        let (value, ty) = match base {
            Selected::Value(ty) => (true, ty),
            Selected::Run(ty) | Selected::Pages(ty) | Selected::Holder { ty, .. } => (false, ty),
        };
        let member = match step {
            PlaceSuffix::Range { .. } => return Ok(self.rangeless(node, ty)),
            PlaceSuffix::Dereference => {
                let place = types.declarations.tree.parent(at)?.ok_or(invalid)?;
                let kind = SemanticIssueKind::MissingDereference {
                    mechanical_fix: "apply `^` only to a reference; name an owned place as itself"
                        .to_owned(),
                };
                return Ok(types
                    .declarations
                    .issue_value(SemanticRule::Type7, place, kind));
            }
            PlaceSuffix::Index { .. } => {
                let kind = SemanticIssueKind::type_mismatch(
                    "an indexable base",
                    types.checked_type_name(ty)?,
                );
                return Ok(types.declarations.issue_value(SemanticRule::Op4, at, kind));
            }
            PlaceSuffix::Member(member) => member,
        };
        let name = types
            .declarations
            .deferred_use_at(at, crate::DeferredUseRole::ProjectedField)?
            .spelling()
            .to_owned();
        if member.variant.is_none() {
            types
                .declarations
                .reject_window_part(at, &name, ty, !value)?;
        }
        // [TYPE-7] a range's referent is no base of a member but its length.
        if let Selected::Run(_) = base
            && let Some(place) = types.declarations.tree.parent(at)?
            && let Some([before, _]) = types
                .declarations
                .tree
                .children_with(place, Production::Psuffix)?
                .windows(2)
                .find(|pair| pair[1] == at)
            && matches!(
                types.declarations.tree.place_suffix(*before)?,
                PlaceSuffix::Dereference
            )
        {
            return Ok(self.implicit_read(node, ReadWhole::RangeReference));
        }
        let measured = !value || ty.measured().is_some();
        if measured && member.variant.is_none() && super::types::measure_named(&name).is_some() {
            let run = if value { "" } else { "a run of " };
            let kind = SemanticIssueKind::type_mismatch(
                "a measured place whose measure table has this row",
                format!("{run}{}", types.checked_type_name(ty)?),
            );
            return Ok(types
                .declarations
                .issue_value(SemanticRule::Type5, at, kind));
        }
        if value {
            types.elaborate_place_member(check_context, at, ty)?;
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        let kind = SemanticIssueKind::type_mismatch(
            "an element of the run, or its `len`",
            format!("the field name `{name}`"),
        );
        Ok(types
            .declarations
            .issue_value(SemanticRule::Type5, at, kind))
    }

    /// [TYPE-7]'s rejection of the place at `node`, or the place `node` is a
    /// step of, which reads `whole`.
    fn implicit_read(&self, node: &crate::NodePath, whole: ReadWhole) -> CheckStop {
        let tree = &self.types.declarations.tree;
        let invalid = || CheckStop::Compiler(SemanticCompilerFailure::InvalidCanonicalTree);
        let mut at = tree.node_with_path(node);
        while let Some(step) = at
            && !matches!(tree.production(step), Ok(Production::Place))
        {
            at = tree.parent(step).ok().flatten();
        }
        let Some(place) = at else {
            return invalid();
        };
        let Ok(Some(pbase)) = tree.first_child_with(place, Production::Pbase) else {
            return invalid();
        };
        let (Ok(name), Ok(written)) = (tree.source_spelling(pbase), tree.source_spelling(place))
        else {
            return invalid();
        };
        let steps = written.strip_prefix(&name).unwrap_or_default();
        let kind = match whole {
            ReadWhole::Reference => SemanticIssueKind::MissingDereference {
                mechanical_fix: writer_references::dereference_before(&name, steps),
            },
            ReadWhole::RangeReference => SemanticIssueKind::MissingDereference {
                mechanical_fix: writer_references::run_in_relation(&writer_references::referent(
                    &name,
                )),
            },
            ReadWhole::Run => SemanticIssueKind::RangeReferentUse {
                mechanical_fix: writer_references::run_in_relation(&written),
            },
            ReadWhole::Pages => SemanticIssueKind::RangeReferentUse {
                mechanical_fix: writer_references::pages_in_relation(&written),
            },
        };
        self.types
            .declarations
            .issue_value(SemanticRule::Type7, place, kind)
    }

    /// The rejection of the range step at `node` over a base of type `base`,
    /// which gives no range kind [REF-4].
    fn rangeless(&self, node: &crate::NodePath, base: CheckedType) -> CheckStop {
        let Some(at) = self.types.declarations.tree.node_with_path(node) else {
            return SemanticCompilerFailure::InvalidCanonicalTree.into();
        };
        match self.types.checked_type_name(base) {
            Ok(base) => self.types.declarations.issue_value(
                SemanticRule::Ref4,
                at,
                SemanticIssueKind::RangeStepOverNoRun {
                    base,
                    mechanical_fix: super::repairs::RANGE_STEP_OVER_NO_RUN,
                },
            ),
            Err(stop) => stop,
        }
    }

    /// The rejection of the operation or the operand at `node`, whose type
    /// meets no row: `operand` is the type
    /// the row takes there and the type found.
    fn untyped(
        &self,
        node: &crate::NodePath,
        operand: Option<(CheckedType, CheckedType)>,
    ) -> CheckStop {
        let invalid = CheckStop::Compiler(SemanticCompilerFailure::InvalidCanonicalTree);
        let Some(at) = self.types.declarations.tree.node_with_path(node) else {
            return invalid;
        };
        let Some((expected, found)) = operand else {
            return self.types.declarations.issue_value(
                SemanticRule::Op7,
                at,
                SemanticIssueKind::invalid_operation(),
            );
        };
        let named = |ty| self.types.checked_value_name(CheckedMode::Own, ty);
        match (named(expected), named(found)) {
            (Ok(expected), Ok(found)) => self.types.declarations.issue_value(
                SemanticRule::Type5,
                at,
                SemanticIssueKind::type_mismatch(expected, found),
            ),
            (Err(stop), _) | (_, Err(stop)) => stop,
        }
    }
}

/// The written form at `node`, as source: the node itself, or for an
/// invariant declaration the relation it states after its name.
fn relation_spelling(tree: &SyntaxView<'_>, node: NodeId) -> String {
    let declares = matches!(
        tree.production(node),
        Ok(Production::HeaderInvariant | Production::InvariantStmt | Production::TypeInvariant)
    );
    let whole = tree.source_spelling(node).unwrap_or_default();
    if !declares {
        return whole;
    }
    let relation = |child: &NodeId| {
        matches!(
            tree.production(*child),
            Ok(Production::RangeClause
                | Production::Relation
                | Production::AffineExpr
                | Production::CompareOp)
        )
    };
    let parts = tree
        .children(node)
        .map(|children| {
            children
                .iter()
                .copied()
                .filter(relation)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let (Some(first), Some(last), Ok((start, _))) =
        (parts.first(), parts.last(), tree.byte_range(node))
    else {
        return whole;
    };
    match (tree.byte_range(*first), tree.byte_range(*last)) {
        (Ok((from, _)), Ok((_, to))) => whole
            .get(from.saturating_sub(start)..to.saturating_sub(start))
            .map_or(whole.clone(), str::to_owned),
        _ => whole,
    }
}

impl Checker<'_, '_> {
    /// The formation of the relation at `node` in `site`'s environment,
    /// recorded nowhere, and what its text keeps: a certificate step's
    /// comparison [PRF-1].
    pub(super) fn form_in(
        &self,
        site: RelationSite<'_>,
        node: NodeId,
    ) -> (Result<Formed<Read>, FormationFailure>, WrittenText) {
        let mut text = WrittenText::default();
        let environment = Environment {
            types: &*self.types,
            site: &site,
            met: None,
        };
        let formed = form_with_text(node, &environment, &mut text);
        (formed, text)
    }

    /// A certificate step's comparison at `node`, its operator as written
    /// and, for integer sides, the comparison as DER-1 writes it, in
    /// `site`'s environment [PRF-1].
    pub(super) fn written_comparison_in(
        &self,
        site: RelationSite<'_>,
        node: NodeId,
    ) -> Result<WrittenComparison<Read>, FormationFailure> {
        written_comparison(
            node,
            &Environment {
                types: &*self.types,
                site: &site,
                met: None,
            },
        )
    }

    /// Why the formation gives the expression at `node` no value in
    /// `site`'s environment, as a clause that names its definition reads it;
    /// `None` where it gives one.
    fn value_failure_in(
        &self,
        site: RelationSite<'_>,
        node: NodeId,
    ) -> (Option<FormationFailure>, Vec<Met>) {
        let met = RefCell::default();
        let failure = value_failure(
            node,
            &Environment {
                types: &*self.types,
                site: &site,
                met: Some(&met),
            },
        );
        (failure, met.into_inner())
    }

    /// The formation of the values a named certificate step writes, in
    /// `site`'s environment [PRF-2].
    pub(super) fn form_atoms_in(
        &self,
        site: RelationSite<'_>,
        atoms: &[NodeId],
    ) -> Result<Arguments, FormationFailure> {
        form_atoms(
            atoms,
            &Environment {
                types: &*self.types,
                site: &site,
                met: None,
            },
        )
    }
}

/// What one relation's formation asks of the unit.
struct Environment<'env, 'unit> {
    types: &'env TypeContext<'unit>,
    site: &'env RelationSite<'env>,
    /// Where the roots and selections the formation reaches are kept, for
    /// `Checker::judge_reads`.
    met: Option<&'env RefCell<Vec<Met>>>,
}

/// The roles a place base's name is used in, by the site it is written at.
const VALUE_ROLES: [LexicalUseRole; 3] = [
    LexicalUseRole::PlaceBase,
    LexicalUseRole::InvariantValue,
    LexicalUseRole::ProofValue,
];

#[cfg(test)]
thread_local! {
    static READS_MET: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The roots and selections this thread's formations have recorded since the
/// last call, for a test that bounds the work a chain of definitions takes.
#[cfg(test)]
pub(crate) fn take_reads_met() -> usize {
    READS_MET.take()
}

impl Environment<'_, '_> {
    fn meet(&self, met: Met) {
        if let Some(all) = self.met {
            #[cfg(test)]
            READS_MET.set(READS_MET.get() + 1);
            all.borrow_mut().push(met);
        }
    }

    fn tree_view(&self) -> &SyntaxView<'_> {
        &self.types.declarations.tree
    }

    fn used(
        &self,
        node: NodeId,
        roles: &[LexicalUseRole],
    ) -> Option<(DeclarationId, DeclarationClass)> {
        let usage = self
            .types
            .declarations
            .resolved_use_at_roles(self.site.check_context, node, roles)
            .ok()?;
        match usage.target() {
            ResolvedTarget::Source { declaration, class } => Some((declaration, class)),
            _ => None,
        }
    }

    /// The expression a `define` abbreviates, where `declaration` is one.
    fn definition(&self, declaration: DeclarationId) -> Option<NodeId> {
        let record = self.types.declarations.resolved.declaration(declaration)?;
        if record.role() != DeclarationRole::Let {
            return None;
        }
        let tree = self.tree_view();
        let node = tree.node_with_path(record.origin().node())?;
        if tree.production(node).ok()? != Production::ContractDefine {
            return None;
        }
        tree.definition(node).ok()
    }

    fn parameter_root(&self, declaration: DeclarationId) -> Option<Root> {
        let function = self.site.function?;
        let ordinal = function
            .parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)?;
        u32::try_from(ordinal).ok().map(Root::Parameter)
    }

    fn type_argument(&self, targ: NodeId) -> Option<CheckedType> {
        let tree = self.tree_view();
        let ty = tree.first_child_with(targ, Production::Type).ok()??;
        if let Some(integer) = self.types.declarations.integer_type(ty).ok()? {
            return Some(CheckedType::Integer(integer));
        }
        for (terminal, float) in [
            (FixedTerminal::F32, FloatType::F32),
            (FixedTerminal::F64, FloatType::F64),
        ] {
            if tree.has_fixed(ty, terminal).ok()? {
                return Some(CheckedType::Float(float));
            }
        }
        let (declaration, _) =
            self.used(ty, &[LexicalUseRole::Type, LexicalUseRole::TypeArgument])?;
        Some(
            substitution(self.types, self.site)
                .and_then(|substitution| substitution.type_argument(declaration))
                .unwrap_or(CheckedType::Generic(declaration)),
        )
    }

    fn member_name(&self, token: usize) -> Option<String> {
        String::from_utf8(self.tree_view().token_bytes(token).ok()?.to_vec()).ok()
    }

    /// A field step: one the value's type declares [REL-2].
    fn field(&self, suffix: NodeId, ty: CheckedType, name: &str) -> Result<StepForm, Unanswered> {
        let CheckedType::Nominal(nominal) = ty else {
            return Err(Unanswered::Stepless(Selected::Value(ty)));
        };
        match &self
            .types
            .nominal(nominal)
            .map_err(|_| Unanswered::Malformed)?
            .kind
        {
            CheckedNominalKind::Box { content, .. } if name == "inner" => {
                Ok(StepForm::Field(0, content.read()))
            }
            CheckedNominalKind::Struct { fields } => fields
                .iter()
                .position(|field| field.name == name)
                .map(|ordinal| {
                    self.meet(Met::Field {
                        suffix,
                        nominal,
                        variant: None,
                        field: ordinal,
                        name: name.to_owned(),
                    });
                    StepForm::Field(
                        u32::try_from(ordinal).unwrap_or(u32::MAX),
                        fields[ordinal].ty,
                    )
                })
                .ok_or(Unanswered::Stepless(Selected::Value(ty))),
            _ => Err(Unanswered::Stepless(Selected::Value(ty))),
        }
    }

    /// A payload step: a field of a variant the value's type declares
    /// [REL-2].
    fn payload(
        &self,
        suffix: NodeId,
        ty: CheckedType,
        variant: &str,
        name: &str,
    ) -> Result<StepForm, Unanswered> {
        let CheckedType::Nominal(nominal) = ty else {
            return Err(Unanswered::Stepless(Selected::Value(ty)));
        };
        let CheckedNominalKind::Enum { variants } = &self
            .types
            .nominal(nominal)
            .map_err(|_| Unanswered::Malformed)?
            .kind
        else {
            return Err(Unanswered::Stepless(Selected::Value(ty)));
        };
        let variant = variants
            .iter()
            .find(|candidate| candidate.name == variant)
            .ok_or(Unanswered::Stepless(Selected::Value(ty)))?;
        let ordinal = variant
            .fields
            .iter()
            .position(|field| field.name == name)
            .ok_or(Unanswered::Stepless(Selected::Value(ty)))?;
        self.meet(Met::Field {
            suffix,
            nominal,
            variant: Some(variant.tag as usize),
            field: ordinal,
            name: name.to_owned(),
        });
        Ok(StepForm::Payload {
            variant: variant.tag,
            field: u32::try_from(ordinal).unwrap_or(u32::MAX),
            ty: variant.fields[ordinal].ty,
        })
    }

    /// The content type of a `Box`.
    fn box_content(&self, ty: CheckedType) -> Option<CheckedType> {
        let CheckedType::Nominal(nominal) = ty else {
            return None;
        };
        match self.types.nominal(nominal).ok()?.kind {
            CheckedNominalKind::Box { content, .. } => Some(content.read()),
            _ => None,
        }
    }

    /// What a subscript selects: an element of a value with elements
    /// [REL-2].
    fn element(&self, ty: CheckedType) -> Result<Selected, Unanswered> {
        let element = ty
            .storage_element()
            .ok_or(Unanswered::Stepless(Selected::Value(ty)))?;
        let element = self
            .types
            .element_type(element)
            .map_err(|_| Unanswered::Malformed)?;
        Ok(match ty {
            CheckedType::Segments { .. } => Selected::Run(element),
            _ => Selected::Value(element),
        })
    }
}

/// The key of a selected row: its spelling and the types its selection
/// fixed.
fn selected_row(row: &GoalOperation) -> Option<SelectedRow> {
    let (family, types) = match row {
        GoalOperation::Integer {
            operation,
            operand_type,
        } => (operation.spelling(), vec![*operand_type]),
        GoalOperation::Float {
            operation,
            operand_type,
        } => (operation.spelling(), vec![*operand_type]),
        GoalOperation::NumericConversion {
            mode,
            source,
            destination,
        } => (
            match mode {
                CheckedConversionMode::Exact => "cvt",
                CheckedConversionMode::Checked => "cvt.checked",
                CheckedConversionMode::Defined => "cvt.defined",
                CheckedConversionMode::Wrap => "cvt.wrap",
                CheckedConversionMode::Nearest => "cvt.nearest",
            },
            vec![source.ty(), destination.ty()],
        ),
        GoalOperation::Reinterpret {
            source,
            destination,
        } => ("reinterpret", vec![source.ty(), destination.ty()]),
        _ => return None,
    };
    Some(SelectedRow { family, types })
}

/// Whether `operands` are those of `row`, and the types it was selected at
/// ones it takes [OP-7].
fn typed_row(row: &GoalOperation, operands: &[CheckedType]) -> Result<(), Unanswered> {
    let (count, admitted) = match row {
        GoalOperation::Integer {
            operation,
            operand_type,
        } => (
            operation.operand_count(),
            operation.accepts_operand_type(*operand_type),
        ),
        GoalOperation::Float {
            operation,
            operand_type,
        } => (
            operation.operand_count(),
            matches!(
                operand_type,
                CheckedType::Float(_) | CheckedType::GenericFloat(_)
            ),
        ),
        GoalOperation::NumericConversion {
            mode,
            source,
            destination,
        } => (1, mode.takes(*source, *destination)),
        GoalOperation::Reinterpret {
            source,
            destination,
        } => (1, source.reinterprets_to(*destination)),
        _ => return Ok(()),
    };
    if operands.len() > count {
        return Err(Unanswered::Untyped(Untyped::At(count)));
    }
    if operands.len() < count {
        return Err(Unanswered::Untyped(Untyped::Row));
    }
    if !admitted {
        // The first operand gives an integer or a float row its type, and a
        // conversion's types are written.
        let inferred = count > 0
            && matches!(
                row,
                GoalOperation::Integer { .. } | GoalOperation::Float { .. }
            );
        return Err(Unanswered::Untyped(if inferred {
            Untyped::At(0)
        } else {
            Untyped::Row
        }));
    }
    for (position, found) in operands.iter().copied().enumerate() {
        let expected = match row {
            GoalOperation::Integer {
                operation,
                operand_type,
            } => operation.argument_type(*operand_type, position),
            GoalOperation::Float { operand_type, .. } => Some(*operand_type),
            GoalOperation::NumericConversion { source, .. }
            | GoalOperation::Reinterpret { source, .. } => Some(source.ty()),
            _ => None,
        };
        if let Some(expected) = expected
            && expected != found
        {
            return Err(Unanswered::Untyped(Untyped::Operand {
                position,
                expected,
                found,
            }));
        }
    }
    Ok(())
}

impl Environment<'_, '_> {
    /// What a selected row denotes in a relation: a domain query's atom, a
    /// conversion that keeps every value, or the application of a row whose
    /// domain holds for every operand [REL-2], which [REL-3] admits in a
    /// clause.
    fn row_form(&self, row: &GoalOperation) -> Result<CallForm, Unanswered> {
        match row {
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Exact,
                source,
                destination,
            } if source == destination || widening_integer_conversion(row) => {
                return Ok(CallForm::Widening(destination.ty()));
            }
            GoalOperation::Integer { operation, .. } if operation.is_defined_query() => {
                return selected_row(row)
                    .map(CallForm::Domain)
                    .ok_or(Unanswered::Malformed);
            }
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Defined,
                ..
            } => {
                return selected_row(row)
                    .map(CallForm::Domain)
                    .ok_or(Unanswered::Malformed);
            }
            _ => {}
        }
        // A row whose domain does not hold for every operand, or that is not
        // pure, is no value of a relation.
        if !admits_row(row) {
            return Err(Unanswered::Refused(Refusal::NotAValue));
        }
        Ok(CallForm::Apply {
            row: selected_row(row).ok_or(Unanswered::Malformed)?,
            result: self.result_type(row)?,
        })
    }

    /// The type of a row's result at its selected types, as
    /// executable code types the call; a checked row's `Result` is the one it
    /// interned for the written row before any relation is formed.
    fn result_type(&self, row: &GoalOperation) -> Result<CheckedType, Unanswered> {
        let checked = |ok: CheckedType, error: PreludeType| -> Result<CheckedType, Unanswered> {
            let error = self
                .types
                .prelude_nominals
                .get(&error)
                .copied()
                .ok_or(Unanswered::Malformed)?;
            self.types
                .prelude_nominals
                .get(&PreludeType::Result(ok, CheckedType::Nominal(error)))
                .copied()
                .map(CheckedType::Nominal)
                .ok_or(Unanswered::Malformed)
        };
        match row {
            GoalOperation::Integer {
                operation,
                operand_type,
            } => match operation.checked_error() {
                Some(CheckedIntegerErrorClass::Overflow) => {
                    checked(*operand_type, PreludeType::Overflow)
                }
                Some(CheckedIntegerErrorClass::DivError) => {
                    checked(*operand_type, PreludeType::DivError)
                }
                None => operation
                    .scalar_result_type(*operand_type)
                    .ok_or(Unanswered::Refused(Refusal::NotAValue)),
            },
            GoalOperation::Float {
                operation,
                operand_type,
            } => Ok(operation.result_type(*operand_type)),
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Checked,
                destination,
                ..
            } => checked(destination.ty(), PreludeType::NarrowError),
            GoalOperation::NumericConversion { destination, .. }
            | GoalOperation::Reinterpret { destination, .. } => Ok(destination.ty()),
            _ => Err(Unanswered::Refused(Refusal::NotAValue)),
        }
    }

    /// The value of a const argument of type `ty` at this instance, as an
    /// affine sum over the const generics it names. A derived argument, such
    /// as `M + 1` passed on by a generic caller, is formed from the symbolic
    /// const operation the checker interned for it; a product of two
    /// symbolic consts, a quotient or a remainder is not affine, so the sum
    /// names that operation itself, one value wherever it is read [CONST-1].
    fn const_value(&self, value: CheckedConst, ty: IntegerType) -> Result<Sum<Root>, Unanswered> {
        Ok(match value {
            CheckedConst::Value(value) => Sum::constant(Num::from(integer_value(ty, value))),
            CheckedConst::Parameter(declaration) => Sum::term(Root::ConstGeneric(
                declaration,
                self.types
                    .const_generic_type(declaration)
                    .map_err(|_| Unanswered::Malformed)?,
            )),
            CheckedConst::Derived(id) => {
                let derived = self
                    .types
                    .derived_const(id)
                    .map_err(|_| Unanswered::Malformed)?;
                let left = self.const_value(derived.left, ty)?;
                let right = self.const_value(derived.right, ty)?;
                match derived.operation {
                    ConstOperation::Add | ConstOperation::Subtract => {
                        let sign = if derived.operation == ConstOperation::Add {
                            Num::ONE
                        } else {
                            Num::from(-1_i128)
                        };
                        let mut sum = left;
                        sum.add_scaled(&right, &sign);
                        sum
                    }
                    ConstOperation::Multiply => match (left.as_constant(), right.as_constant()) {
                        (Some(scale), _) => right.scaled(scale),
                        (_, Some(scale)) => left.scaled(scale),
                        (None, None) => Sum::term(Root::DerivedConst(id, ty)),
                    },
                    ConstOperation::Divide | ConstOperation::Remainder => {
                        Sum::term(Root::DerivedConst(id, ty))
                    }
                }
            }
        })
    }

    /// The operation a named call applies, at the types [OP-17] selects: the
    /// first operand's for an integer or float row (a nullary float row's
    /// written type argument), the written pair for a conversion.
    fn named_row(
        &self,
        spelling: &str,
        type_args: &[CheckedType],
        operands: &[CheckedType],
    ) -> Result<GoalOperation, Unanswered> {
        let first = operands.first().copied();
        let untyped = Unanswered::Untyped(Untyped::Row);
        if let Some(operation) = named_integer_operation(spelling) {
            return Ok(GoalOperation::Integer {
                operation,
                operand_type: first.ok_or(untyped)?,
            });
        }
        if let Some(operation) = named_float_operation(spelling) {
            return Ok(GoalOperation::Float {
                operation,
                operand_type: first
                    .or_else(|| type_args.first().copied())
                    .ok_or(untyped)?,
            });
        }
        let pair = || match type_args {
            [source, destination] => Some((
                CheckedNumericType::from_type(*source)?,
                CheckedNumericType::from_type(*destination)?,
            )),
            _ => None,
        };
        if let Some(mode) = conversion_mode(spelling) {
            let (source, destination) = pair().ok_or(Unanswered::Refused(Refusal::NotAValue))?;
            return Ok(GoalOperation::NumericConversion {
                mode,
                source,
                destination,
            });
        }
        if spelling == "reinterpret" {
            let (source, destination) = pair().ok_or(Unanswered::Refused(Refusal::NotAValue))?;
            return Ok(GoalOperation::Reinterpret {
                source,
                destination,
            });
        }
        // A row with no relation meaning, such as an allocation.
        Err(Unanswered::Refused(Refusal::NotAValue))
    }
}

impl Env for Environment<'_, '_> {
    fn tree(&self) -> &SyntaxView<'_> {
        self.tree_view()
    }

    fn domain_side(&self) -> DomainSide {
        DomainSide::ProvedBefore
    }

    fn version(&self, root: &Root, entry: bool) -> Option<Version> {
        match (self.site.site, root) {
            (
                _,
                Root::Bound(_) | Root::ConstGeneric(..) | Root::DerivedConst(..) | Root::Const(_),
            ) => (!entry).then_some(Version::AtPoint),
            (Site::Requires, _) => (!entry).then_some(Version::Entry),
            (Site::Ensures, Root::Result(_) | Root::Routed { .. }) => {
                (!entry).then_some(Version::Exit)
            }
            // [MSR-3] a postcondition reads a reference parameter whose row
            // writes it at two versions, and every other parameter at its
            // one version at entry; the entry former names the first kind.
            (Site::Ensures, Root::Parameter(ordinal)) => {
                let function = self.site.function?;
                let parameter = function.parameters.get(usize::try_from(*ordinal).ok()?)?;
                match (
                    entry,
                    super::ensures::parameter_has_exit_state(function, parameter),
                ) {
                    (true, true) | (false, false) => Some(Version::Entry),
                    (false, true) => Some(Version::Exit),
                    (true, false) => None,
                }
            }
            (Site::Ensures, _) => (!entry).then_some(Version::Exit),
            (Site::TypeInvariant | Site::HeaderInvariant | Site::LocalInvariant, _) => {
                (!entry).then_some(Version::AtPoint)
            }
        }
    }

    fn binder(&self) -> Option<Root> {
        (self.site.site == Site::TypeInvariant && self.site.binder.is_some())
            .then_some(Root::Parameter(0))
    }

    fn binder_declaration(&self, binder: NodeId) -> Option<DeclarationId> {
        self.types
            .declarations
            .declaration_at(binder, DeclarationRole::RangeBinder)
            .ok()
            .map(|declaration| declaration.id())
    }

    fn used_declaration(&self, pbase: NodeId) -> Option<DeclarationId> {
        self.used(pbase, &VALUE_ROLES)
            .map(|(declaration, _)| declaration)
    }

    fn pending_read(&self, pbase: NodeId) -> Option<super::super::kernel::relation::PendingRead> {
        self.types
            .declarations
            .pending_read(self.site.check_context, pbase, &VALUE_ROLES)
    }

    fn name(&self, place: NodeId, pbase: NodeId) -> Result<Name, Unanswered> {
        let unbound = Unanswered::Refused(Refusal::UnboundRoot);
        if let Ok(Some(spelling)) = self
            .types
            .declarations
            .postcondition_selector_spelling(self.site.check_context, place)
        {
            // Only a postcondition binds the results, and a routed one binds
            // its route's field binders in place of the routed result.
            if self.site.site != Site::Ensures {
                return Err(unbound);
            }
            let datum =
                Checker::active_result_datum(self.site.check_context, &spelling).ok_or(unbound)?;
            return Ok(Name::Value {
                root: match datum.route {
                    Some(PayloadRoute { tag, field, .. }) => Root::Routed {
                        ordinal: datum.ordinal,
                        variant: tag,
                        field,
                    },
                    None => Root::Result(datum.ordinal),
                },
                selected: Selected::Value(datum.ty),
            });
        }
        let (declaration, class) = self.used(pbase, &VALUE_ROLES).ok_or(unbound)?;
        if let Some(expression) = self.definition(declaration) {
            return Ok(Name::Define(expression));
        }
        if let Some((binder, selected)) = self.site.binder
            && binder == declaration
        {
            return Ok(Name::Value {
                root: Root::Parameter(0),
                selected,
            });
        }
        if let Some(position) = self
            .site
            .iterations
            .and_then(|names| names.iter().position(|name| *name == declaration))
        {
            // A counted loop's binder is a `u64` [LOOP-1].
            return Ok(Name::Value {
                root: Root::Iteration(u8::try_from(position).map_err(|_| Unanswered::Malformed)?),
                selected: Selected::Value(CheckedType::Integer(IntegerType::U64)),
            });
        }
        match class {
            DeclarationClass::ConstGeneric => {
                let ty = self
                    .types
                    .const_generic_type(declaration)
                    .map_err(|_| Unanswered::Malformed)?;
                // A const generic this instance does not bind stands for
                // itself, as at its function's symbolic instance.
                let argument = substitution(self.types, self.site)
                    .and_then(|substitution| substitution.const_argument(declaration))
                    .unwrap_or(CheckedConst::Parameter(declaration));
                Ok(Name::Integer {
                    value: self.const_value(argument, ty)?,
                    ty,
                })
            }
            DeclarationClass::NamedConst => {
                let constant = self
                    .types
                    .constants
                    .get(&declaration)
                    .copied()
                    .ok_or(Unanswered::Malformed)?;
                let constant = self
                    .types
                    .constant(constant)
                    .map_err(|_| Unanswered::Malformed)?;
                match &constant.value {
                    CheckedValue::Integer { ty, bits } => Ok(Name::Integer {
                        value: Sum::constant(Num::from(integer_value(*ty, *bits))),
                        ty: *ty,
                    }),
                    value => Ok(Name::Value {
                        root: Root::Const(declaration),
                        selected: Selected::Value(value.ty()),
                    }),
                }
            }
            DeclarationClass::Value => {
                let local = self
                    .site
                    .bindings
                    .and_then(|bindings| bindings.get(&declaration))
                    .ok_or(unbound)?;
                self.meet(Met::Root { place, declaration });
                let root = self
                    .parameter_root(declaration)
                    .unwrap_or(Root::Local(local.binding));
                let selected = match local.mode {
                    CheckedMode::Own => Selected::Value(local.ty),
                    mode => Selected::Holder {
                        ty: local.ty,
                        range: mode.is_range(),
                    },
                };
                Ok(Name::Value { root, selected })
            }
            // A function, a type or another name that is no value.
            _ => Err(Unanswered::Refused(Refusal::NotAValue)),
        }
    }

    fn const_generic_name(&self, declaration: DeclarationId) -> Option<String> {
        self.types
            .declarations
            .declaration_spelling(declaration)
            .ok()
    }

    fn const_field(&self, declaration: DeclarationId, fields: &[u32]) -> Option<Num> {
        let constant = self.types.constants.get(&declaration).copied()?;
        let mut held = &self.types.constant(constant).ok()?.value;
        for field in fields {
            let CheckedValue::Struct { fields, .. } = held else {
                return None;
            };
            held = fields.get(*field as usize)?;
        }
        match held {
            CheckedValue::Integer { ty, bits } => Some(Num::from(integer_value(*ty, *bits))),
            _ => None,
        }
    }

    fn literal(&self, atom: NodeId, token: usize) -> Result<Literal, Unanswered> {
        let bytes = self
            .tree_view()
            .token_bytes(token)
            .map_err(|_| Unanswered::Malformed)?;
        if is_generic_numeric_literal(bytes) {
            // `0_T` or `1_T`: the numeric identity of a type parameter.
            let (declaration, _) = self
                .used(atom, &[LexicalUseRole::GenericNumericSuffix])
                .ok_or(Unanswered::Malformed)?;
            let one = bytes.first() == Some(&b'1');
            let (single, double) = if one {
                (1.0_f32, 1.0_f64)
            } else {
                (0.0_f32, 0.0_f64)
            };
            return match substitution(self.types, self.site)
                .and_then(|substitution| substitution.type_argument(declaration))
                .unwrap_or(CheckedType::Generic(declaration))
            {
                CheckedType::Float(FloatType::F32) => {
                    Ok(Literal::Float(FloatType::F32, u64::from(single.to_bits())))
                }
                CheckedType::Float(FloatType::F64) => {
                    Ok(Literal::Float(FloatType::F64, double.to_bits()))
                }
                ty @ (CheckedType::Integer(_)
                | CheckedType::Generic(_)
                | CheckedType::GenericInt(_)) => Ok(Literal::Integer(i128::from(one), ty)),
                _ => Err(Unanswered::Refused(Refusal::NotAValue)),
            };
        }
        match self.types.declarations.parse_literal(atom, token) {
            Ok(CheckedValue::Integer { ty, bits }) => Ok(Literal::Integer(
                integer_value(ty, bits),
                CheckedType::Integer(ty),
            )),
            Ok(CheckedValue::Float { ty, bits }) => Ok(Literal::Float(ty, bits)),
            // A text, byte or character literal is no value of a relation.
            _ => Err(Unanswered::Refused(Refusal::NotAValue)),
        }
    }

    fn step(
        &self,
        selected: Selected,
        suffix: NodeId,
        next: Option<NodeId>,
    ) -> Result<StepForm, Unanswered> {
        let tree = self.tree_view();
        let no_step = Unanswered::Stepless(selected);
        // A reference not yet followed by `^` selects no value to step
        // below, which [TYPE-7] rejects.
        let unselected = Unanswered::Unfollowed;
        match tree
            .place_suffix(suffix)
            .map_err(|_| Unanswered::Malformed)?
        {
            PlaceSuffix::Dereference => match selected {
                Selected::Holder { ty, range } => {
                    self.meet(Met::Referent);
                    Ok(StepForm::Referent(if range {
                        Selected::Run(ty)
                    } else {
                        Selected::Value(ty)
                    }))
                }
                _ => Err(no_step),
            },
            PlaceSuffix::Index { .. } => match selected {
                Selected::Run(element) => Ok(StepForm::Element(Selected::Value(element))),
                Selected::Pages(element) => Ok(StepForm::Element(Selected::Run(element))),
                Selected::Value(ty) => Ok(StepForm::Element(self.element(ty)?)),
                Selected::Holder { .. } => Err(unselected),
            },
            // A relation reads one value, so no range step is a read of one;
            // [REF-4] judges first whether the base has a run to select.
            PlaceSuffix::Range { .. } => match selected {
                Selected::Value(ty) if self.types.range_kind(ty) == Some(false) => Err(no_step),
                _ => Err(Unanswered::Refused(Refusal::NoSuchStep)),
            },
            PlaceSuffix::Member(member) => {
                let name = self
                    .member_name(member.field)
                    .ok_or(Unanswered::Malformed)?;
                if let Some(variant) = member.variant {
                    let variant = self.member_name(variant).ok_or(Unanswered::Malformed)?;
                    return match selected {
                        Selected::Value(ty) => self.payload(suffix, ty, &variant, &name),
                        Selected::Holder { .. } => Err(unselected),
                        Selected::Run(_) | Selected::Pages(_) => Err(no_step),
                    };
                }
                let following = next.and_then(|next| match tree.place_suffix(next).ok()? {
                    PlaceSuffix::Member(member) if member.variant.is_none() => {
                        self.member_name(member.field)
                    }
                    _ => None,
                });
                match selected {
                    Selected::Value(CheckedType::Window {
                        shape: WindowShape::Paged,
                        ..
                    }) if name == "pages" && following.as_deref() == Some("len") => {
                        Ok(StepForm::Measure {
                            measure: CheckedMeasure::Pages,
                            consumed: 2,
                        })
                    }
                    Selected::Value(
                        ty @ CheckedType::Window {
                            shape: WindowShape::Paged,
                            ..
                        },
                    ) if name == "pages" => match self.element(ty)? {
                        Selected::Value(element) | Selected::Run(element) => {
                            Ok(StepForm::Pages(element))
                        }
                        Selected::Holder { .. } | Selected::Pages(_) => Err(Unanswered::Malformed),
                    },
                    Selected::Run(_) if name == "len" => Ok(StepForm::Measure {
                        measure: CheckedMeasure::Length,
                        consumed: 1,
                    }),
                    Selected::Value(ty) => {
                        if let Some(measure) = super::types::measure_named(&name) {
                            let present = |ty: CheckedType| {
                                ty.measured()
                                    .is_some_and(|kind| measure.cell(kind) != MeasureCell::Absent)
                            };
                            if present(ty) {
                                return Ok(StepForm::Measure {
                                    measure,
                                    consumed: 1,
                                });
                            }
                            // The prelude's one record of `free_empty`
                            // measures a boxed window's content [OP-14]; a
                            // program writes the content step.
                            if tree
                                .is_prelude_node(suffix)
                                .map_err(|_| Unanswered::Malformed)?
                                && let Some(content) = self.box_content(ty)
                                && present(content)
                            {
                                return Ok(StepForm::Content(content));
                            }
                        }
                        self.field(suffix, ty, &name)
                    }
                    Selected::Holder { .. } => Err(unselected),
                    Selected::Run(_) | Selected::Pages(_) => Err(no_step),
                }
            }
        }
    }

    fn argument(&self, ty: CheckedType) -> bool {
        substitution(self.types, self.site).is_some_and(|substitution| {
            !substitution.is_symbolic()
                && substitution
                    .entries()
                    .iter()
                    .any(|(_, argument)| matches!(argument, super::generics::GenericArgument::Type(given) if *given == ty))
        })
    }

    fn parts(&self, ty: CheckedType) -> Parts {
        match ty {
            // [OP-16] the capability table decides whether a type is an equality
            // type: `Box<T>` is none whatever `T` is, and neither is a type
            // whose declaration removes a capability. Where the table cannot
            // read a part, a type parameter's or a symbolic constant's, the
            // parts below decide at this instance.
            _ if self.types.equality_type(ty) == Some(false) => Parts::Opaque,
            _ => super::super::kernel::state::Types {
                nominals: &self.types.nominals,
                elements: &self.types.elements,
                derived_consts: &self.types.derived_consts,
                constants: &self.types.checked_constants,
            }
            .parts(ty),
        }
    }

    /// V's number, where the operand's type has variants and V is one of
    /// them [REL-5] condition 2.
    fn variant(&self, ty: CheckedType, variant: NodeId) -> Result<u32, Unanswered> {
        let no_variant = Unanswered::Refused(Refusal::NotAVariant);
        let name = self
            .types
            .declarations
            .deferred_use_at(variant, crate::DeferredUseRole::TestedVariant)
            .map_err(|_| Unanswered::Malformed)?
            .spelling()
            .to_owned();
        match ty {
            CheckedType::Bool => match name.as_str() {
                "True" => Ok(truth_tag(true)),
                "False" => Ok(truth_tag(false)),
                _ => Err(no_variant),
            },
            CheckedType::Nominal(nominal) => match &self
                .types
                .nominal(nominal)
                .map_err(|_| Unanswered::Malformed)?
                .kind
            {
                CheckedNominalKind::Enum { variants } => variants
                    .iter()
                    .find(|candidate| candidate.name == name)
                    .map(|candidate| candidate.tag)
                    .ok_or(no_variant),
                _ => Err(no_variant),
            },
            _ => Err(no_variant),
        }
    }

    fn call(&self, call: NodeId, operands: &[CheckedType]) -> Result<CallForm, Unanswered> {
        let tree = self.tree_view();
        // A call of a function or a constructor is no value of a relation
        // [REL-2]: a function states its result through its `ensures`.
        let no_value = Unanswered::Refused(Refusal::NotAValue);
        if tree
            .is_constructor_call(call)
            .map_err(|_| Unanswered::Malformed)?
        {
            return Err(no_value);
        }
        let callee = tree
            .first_child_with(call, Production::Callee)
            .ok()
            .flatten()
            .ok_or(Unanswered::Malformed)?;
        let roles = [
            LexicalUseRole::IdentifierCallee,
            LexicalUseRole::OperationCallee,
        ];
        let usage = self
            .types
            .declarations
            .use_at_roles(self.site.check_context, callee, &roles)
            .map_err(|_| Unanswered::Malformed)?;
        let ResolvedTarget::Operation(operation) = usage.target() else {
            return Err(no_value);
        };
        let spelling = crate::operation_family_spelling(operation).ok_or(Unanswered::Malformed)?;
        if let Some(operation) = TruthOperation::ALL
            .into_iter()
            .find(|operation| operation.spelling() == spelling)
        {
            return Ok(CallForm::Connective(operation));
        }
        // A type argument the formation reads no numeric type from selects
        // no row whose result is a value of a relation.
        let type_args = match tree.argument_list(call).ok().flatten() {
            Some(targs) => tree
                .children_with(targs, Production::Targ)
                .map_err(|_| Unanswered::Malformed)?
                .into_iter()
                .map(|targ| {
                    self.type_argument(targ)
                        .ok_or(Unanswered::Refused(Refusal::NotAValue))
                })
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        let row = self.named_row(spelling, &type_args, operands)?;
        // Only a conversion's types, and those of a row with no operand, are
        // written [TYPE-5].
        let inferred = matches!(
            row,
            GoalOperation::Integer { .. } | GoalOperation::Float { .. }
        );
        if inferred && !type_args.is_empty() && !operands.is_empty() {
            return Err(Unanswered::Untyped(Untyped::Row));
        }
        typed_row(&row, operands)?;
        self.row_form(&row)
    }

    fn infix(&self, operator: NodeId, operands: &[CheckedType]) -> Result<CallForm, Unanswered> {
        let operation = self
            .types
            .declarations
            .infix_operation(operator)
            .map_err(|_| Unanswered::Malformed)?;
        let operand_type = operands.first().copied().ok_or(Unanswered::Malformed)?;
        let row = GoalOperation::Integer {
            operation,
            operand_type,
        };
        typed_row(&row, operands)?;
        self.row_form(&row)
    }
}

impl DeclarationInventory<'_> {
    /// Refuses an entry former written outside a relation [REL-5]; whether a
    /// relation or a contract's definition may write one is judged where it is
    /// formed.
    pub(super) fn check_entry_positions(&self) -> Result<(), CheckStop> {
        for base in self
            .tree
            .descendants_with(self.tree.root(), Production::Pbase)?
        {
            if !self.tree.has_fixed(base, FixedTerminal::Entry)? {
                continue;
            }
            let mut ancestor = self.tree.parent(base)?;
            let mut related = false;
            while let Some(node) = ancestor {
                match self.tree.production(node)? {
                    Production::ContractDefine
                    | Production::RequiresClause
                    | Production::HeaderInvariant
                    | Production::InvariantStmt
                    | Production::TypeInvariant
                    | Production::EnsuresClause => {
                        related = true;
                        break;
                    }
                    Production::FnDecl | Production::FnSig => break,
                    _ => ancestor = self.tree.parent(node)?,
                }
            }
            if !related {
                return self.issue_node(
                    SemanticRule::Rel5,
                    base,
                    SemanticIssueKind::InvalidEntryFormer {
                        mechanical_fix: super::repairs::entry_outside_postcondition_repair(),
                    },
                );
            }
        }
        Ok(())
    }
}
