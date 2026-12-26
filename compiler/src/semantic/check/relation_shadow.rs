//! The active checker's environment for the relation formation of
//! `kernel::relation` [REL-1], the recording a compiler test reads, the
//! unit's contract table the new checker's sources read, and the rejection
//! the draft's rules give where that formation refuses [REL-5].
//!
//! While a test records, or while the unit is judged under the draft's rules
//! [`crate::RuleSet::Draft`], each site of the active checker forms its
//! relation a second time through [`kernel::relation::form_with_text`] just before its
//! own formation. A test's recording keeps both outcomes, and each
//! requirement and postcondition formed is kept in the unit's contract
//! table, its clause's first formation. Under the draft's
//! rules a refused form stops the site with the draft's [REL-5] rejection in
//! place of the active outcome, unless the active checker rejects the same
//! node, or one containing it, by a rule the draft defines before REL-5 that
//! itself rejects that form: at one node that earlier rule's rejection is
//! the one [DIAG-4]. A relation this formation forms and the active one
//! refuses or stops at is the new checker's alone to judge
//! ([`super::super::model::MovedClause`]), once what it reads is found
//! accessible, live and valid; one that stops at a compiler limit, where the
//! active formation refuses it, stops as unsupported. Under the
//! active rules with no recording nothing here runs, so no verdict of theirs
//! changes.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::PoisonError;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, is_generic_numeric_literal};
use crate::syntax::views::{PlaceSuffix, SyntaxView, TruthOperation};
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
};

use super::super::entailment::integer_value;
use super::super::goal::{GoalOperation, widening_integer_conversion};
use super::super::kernel::relation::recording::{self, FormationRecord, OldOutcome, Site};
use super::super::kernel::certificate::recording::{TypeInvariantName, WrittenCertificate};
use super::super::kernel::sources::contracts::{ClauseKind, Contract};
use super::super::kernel::state::truth_tag;
use super::super::kernel::number::Num;
use super::super::kernel::relation::{
    Bound, CallForm, DomainSide, Env, FormationFailure, Formed, Literal, Name,
    Arguments, Oversized, Parts, Read, ReadWhole, Refusal, Root, Selected, SelectedRow, StepForm, Sum, Unanswered, Untyped,
    Version, WrittenComparison, WrittenText, form_atoms, form_with_text, value_failure, written_comparison,
};
use super::super::{
    RelationPlace, SemanticCompilerFailure, SemanticIssueKind, SemanticLocation, SemanticRule, UnsupportedSemanticFeature,
};
use super::super::model::{
    CheckedConst, CheckedConversionMode, CheckedIntegerErrorClass,
    CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedNumericType, CheckedType, CheckedValue,
    ConstOperation, FloatType, IntegerType, MeasureCell, MovedClause, NominalId, WindowShape,
};
use super::expressions::calls::{conversion_mode, named_float_operation, named_integer_operation};
use super::generics::{GenericParameter, GenericSubstitution};
use super::repairs::writer_references;
use super::super::postcondition::{CheckedPostconditionSelector, PayloadRoute};
use super::{
    CheckContext, CheckStop, Checker, FunctionContext, FunctionSignature, LocalBinding,
    PreludeType, TypeContext,
};

/// One relation formed by the new formation, waiting for the active
/// formation's outcome.
pub(super) struct Shadow {
    /// Whether the new formation formed it.
    formed: bool,
    /// What a test's recording keeps, where a test records.
    record: Option<Recorded>,
    /// The draft's rejection of a refused form, under the draft's rules.
    draft: Option<DraftStop>,
    /// The rejection of the place [TYPE-7] rejects, which the draft defines
    /// before [REL-5] and which is the one such rule the formation finds
    /// itself. It stands for an active rejection of how the relation is
    /// written, whose own reason may be of a form the draft admits, and for
    /// an active one of [TYPE-7], which may name a step of the place.
    preceded: Option<CheckStop>,
    /// Whether the relation is refused at a concrete instance of its generic
    /// declaration, where it states nothing [REL-3].
    inactive: bool,
    /// Whether the active formation left the relation unformed.
    unformed: bool,
    /// The node of the compiler limit the new formation stopped at.
    limit: Option<crate::NodePath>,
    /// What the relation reads, as far as the new formation reached.
    met: Vec<Met>,
}

/// A root or a selection a relation writes, which rules outside the relation
/// formation judge: the formation itself asks only whether it has a value.
#[derive(Clone, Debug)]
enum Met {
    /// A binding the place `place` starts at [OWN-17].
    Root { place: NodeId, declaration: DeclarationId },
    /// The referent of the last root [REF-2].
    Referent,
    /// A field the suffix `suffix` selects, a variant's where `variant` gives
    /// its position [MOD-5].
    Field { suffix: NodeId, nominal: NominalId, variant: Option<usize>, field: usize, name: String },
}

/// One clause or definition whose reads are judged, at `node`.
#[derive(Clone, Copy)]
pub(super) struct Judged<'site> {
    pub(super) check_context: &'site CheckContext<'site>,
    pub(super) bindings: Option<&'site HashMap<DeclarationId, LocalBinding>>,
    pub(super) node: NodeId,
    /// The function whose postcondition it is, the one place that reads a
    /// value at entry [MSR-3].
    pub(super) postcondition: Option<&'site FunctionSignature>,
}

/// Which checker judges a relation, once both have formed it.
pub(super) enum Decided<T> {
    /// The active checker formed it.
    Active(T),
    /// The new checker alone; a function it does not decide reports the stop.
    Moves(super::super::SemanticUnsupported),
    /// The relation states nothing at this concrete instance [REL-3], where
    /// the active formation gave this.
    Inactive(CheckStop),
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

/// The draft's [REL-5] rejection of a refused form, with what lets an
/// active rejection at the same node stand in its place.
struct DraftStop {
    stop: CheckStop,
    /// The refused node.
    node: crate::NodePath,
    /// The rules the draft defines before REL-5 that reject some form of the
    /// refusal's reason [`Refusal::earlier_rules`].
    earlier: &'static [&'static str],
    /// Whether the refusal is one of an operation's operand types, which the
    /// active formation judges the same way wherever it reaches them.
    typing: bool,
}

impl DraftStop {
    /// Whether `active` rejects the refused node, or a node containing it,
    /// under a rule the rule map gives to one of the earlier rules. Then that
    /// rule and REL-5 are established at one node, and [DIAG-4] cites the
    /// one the draft defines first. An operand's type stands only where the
    /// active formation stopped before it.
    fn yields_to<T>(&self, active: &Result<T, CheckStop>) -> bool {
        if self.typing {
            return !matches!(active, Err(CheckStop::Unsupported(_)));
        }
        let Err(CheckStop::Issue(issue)) = active else {
            return false;
        };
        let SemanticLocation::SourceNode(path, _) = &issue.location;
        self.node.components().starts_with(path.components())
            && crate::spec::draft::destinations(issue.rule.id())
                .iter()
                .any(|rule| {
                    self.earlier.contains(rule) && crate::spec::draft::rejects_before(rule, "REL-5")
                })
    }
}

/// One relation as a test's recording keeps it, but the active outcome.
struct Recorded {
    site: Site,
    home: Option<(String, String)>,
    range: bool,
    spelling: String,
    node: Option<crate::NodePath>,
    new: Result<Formed<Read>, FormationFailure>,
    type_bound: Option<Box<Bound<Read>>>,
    elsewhere: Vec<(Site, Result<Formed<Read>, FormationFailure>)>,
}

impl Shadow {
    /// This formation, which no test's recording keeps.
    pub(super) fn unrecorded(self) -> Self {
        Self { record: None, ..self }
    }

    /// Records this relation with the active formation's outcome `old`, and
    /// gives the outcome of the rules the unit is judged under: the draft's
    /// rejection where it has one and `active` is no rejection it yields to,
    /// else `active`.
    fn settled<T>(self, old: OldOutcome, active: Result<T, CheckStop>) -> Result<T, CheckStop> {
        if let Some(recorded) = self.record {
            recording::record(FormationRecord {
                site: recorded.site,
                home: recorded.home,
                range: recorded.range,
                spelling: recorded.spelling,
                node: recorded.node,
                old,
                new: recorded.new,
                type_bound: recorded.type_bound,
                elsewhere: recorded.elsewhere,
            });
        }
        match (self.draft, self.preceded, active) {
            (Some(draft), _, active) if !draft.yields_to(&active) => Err(draft.stop),
            (_, Some(stop), Err(CheckStop::Issue(issue)))
                if issue.unformed.is_some() || issue.rule == SemanticRule::Type7 =>
            {
                Err(stop)
            }
            (_, _, active) => active,
        }
    }
}

fn outcome<T>(old: &Result<T, CheckStop>) -> OldOutcome {
    match old {
        Ok(_) => OldOutcome::Formed,
        Err(CheckStop::Issue(issue)) => OldOutcome::Refused(issue.rule.id()),
        Err(_) => OldOutcome::Stopped,
    }
}

/// Settles `shadow` with the active formation's outcome `old`: recorded where
/// a test records, and replaced by the draft's rejection where it has one.
pub(super) fn recorded<T>(shadow: Option<Shadow>, old: Result<T, CheckStop>) -> Result<T, CheckStop> {
    match shadow {
        Some(shadow) => shadow.settled(outcome(&old), old),
        None => old,
    }
}

/// The formations of a range clause, which the active one may leave unformed
/// at a concrete instance.
pub(super) fn range_formed<T>(
    shadow: Option<Shadow>,
    active: Result<Option<T>, CheckStop>,
) -> (Option<Shadow>, Result<Option<T>, CheckStop>) {
    let unformed = matches!(active, Ok(None));
    (shadow.map(|shadow| Shadow { unformed, ..shadow }), active)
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
                Some((_, Selected::Value(CheckedType::Nominal(nominal)) | Selected::Holder { ty: CheckedType::Nominal(nominal), .. })),
            ) => Some(nominal),
            _ => None,
        }
    }
}

/// The template of the struct or enum `nominal` is an instance of, by its
/// index, and the instance's arguments; `None` for a nominal the compiler
/// owns.
fn nominal_instance<'t>(types: &'t TypeContext<'_>, nominal: NominalId) -> Option<&'t (usize, GenericSubstitution)> {
    types.source_nominal_instances.get(nominal.0 as usize)?.as_ref()
}

/// The arguments of the instance `site` forms its relation at: the
/// function's, or those of the struct whose invariant it is.
fn substitution<'t>(types: &'t TypeContext<'_>, site: &RelationSite<'t>) -> Option<&'t GenericSubstitution> {
    match site.function {
        Some(function) => Some(&function.substitution),
        None => nominal_instance(types, site.declaring()?).map(|(_, substitution)| substitution),
    }
}

impl Checker<'_, '_> {
    /// The new formation of the relation at `node`, where a test records or
    /// the unit is judged under the draft's rules.
    pub(super) fn shadow_relation(&self, site: RelationSite<'_>, node: NodeId) -> Option<Shadow> {
        self.shadow_contract(site, node, None)
    }

    /// [`Self::shadow_relation`], where a contract's relation is kept in the
    /// unit's contract table for the new checker's sources. Every
    /// postcondition keeps its selector, including a range postcondition.
    pub(super) fn shadow_contract(
        &self,
        site: RelationSite<'_>,
        node: NodeId,
        selector: Option<&CheckedPostconditionSelector>,
    ) -> Option<Shadow> {
        let draft = self.types.declarations.rule_set() == crate::RuleSet::Draft;
        let recording = recording::records();
        if !draft && !recording::active() {
            return None;
        }
        let met = RefCell::default();
        let formed_at = |site: &RelationSite<'_>, text: &mut _, met| {
            form_with_text(node, &Environment { types: &*self.types, site, met }, text)
        };
        let mut text = WrittenText::default();
        let new = formed_at(&site, &mut text, Some(&met));
        self.keep_contract(&site, node, selector, &new, &text);
        let formed = new.is_ok();
        let symbolic = self.at_symbolic_instance(&site);
        let inactive = !symbolic && matches!(new, Err(FormationFailure::Refused { .. }));
        let limit = match &new {
            Err(FormationFailure::Unsupported { node, .. }) => Some(node.clone()),
            _ => None,
        };
        let preceded = match &new {
            Err(FormationFailure::Preceded { node, whole, .. }) if draft => Some(self.implicit_read(node, *whole)),
            _ => None,
        };
        let draft = if draft && symbolic {
            self.draft_rejection(site.site, &new, text.oversized)
        } else {
            None
        };
        let record = if recording {
            // The same scope under every other site's environment, which
            // differs only in the versions and results it binds.
            let elsewhere = Site::ALL
                .into_iter()
                .filter(|other| *other != site.site)
                .map(|other| (other, formed_at(&RelationSite { site: other, ..site }, &mut WrittenText::default(), None)))
                .collect();
            Some(self.recorded_relation(site, node, new, text.type_bound, elsewhere))
        } else {
            None
        };
        Some(Shadow { formed, record, draft, preceded, inactive, unformed: false, limit, met: met.into_inner() })
    }

    /// Whether the unit's contract table is filled for the new checker's
    /// sources: under the draft's rules, or where a test records the
    /// relation formation.
    pub(super) fn keeps_contracts(&self) -> bool {
        self.types.declarations.rule_set() == crate::RuleSet::Draft || recording::active()
    }

    /// What decides the relation written at `judged.node`, where the active
    /// formation gave `active`. The draft's rejection stands as
    /// [`recorded`] orders it. Under the draft's rules the new formation also
    /// decides a form the active one refuses or stops at: one it forms is the
    /// new checker's, and one it stops at as a compiler limit stops as
    /// unsupported. Neither formation then has shown that the relation's
    /// reads are ones it may make, so they are judged first.
    pub(super) fn decided<T>(
        &mut self,
        judged: Judged<'_>,
        shadow: Option<Shadow>,
        active: Result<T, CheckStop>,
    ) -> Result<Decided<T>, CheckStop> {
        let Some(mut shadow) = shadow else {
            return active.map(Decided::Active);
        };
        let declarations = &self.types.declarations;
        let active = match declarations.refused_entry_former(judged.node, judged.postcondition)? {
            Some(refusal) => Err(refusal),
            None => active,
        };
        let met = std::mem::take(&mut shadow.met);
        let (formed, inactive, limit) = (shadow.formed, shadow.inactive, shadow.limit.take());
        let refused = shadow.draft.is_some();
        let old = if shadow.unformed { OldOutcome::Unformed } else { outcome(&active) };
        let stop = match shadow.settled(old, active) {
            Ok(value) => return Ok(Decided::Active(value)),
            Err(stop @ CheckStop::Compiler(_)) => return Err(stop),
            Err(stop) => stop,
        };
        if refused || self.types.declarations.rule_set() != crate::RuleSet::Draft {
            return Err(stop);
        }
        if inactive {
            return Ok(Decided::Inactive(stop));
        }
        if !formed && limit.is_none() {
            return Err(stop);
        }
        self.judge_reads(judged, &met)?;
        let at = match &limit {
            Some(limit) => self
                .types
                .declarations
                .tree
                .node_with_path(limit)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
            None => judged.node,
        };
        let stop = match stop {
            CheckStop::Unsupported(stop) => stop,
            _ => self.types.declarations.unsupported_at(UnsupportedSemanticFeature::UnjudgedClause, at)?,
        };
        if limit.is_some() {
            return Err(CheckStop::Unsupported(stop));
        }
        Ok(Decided::Moves(stop))
    }

    /// [`Self::decided`] for a clause of the contract of `context`'s function,
    /// whose contract is kept under `kept`: one the new checker decides joins
    /// `moved` and gives `None`, and one that states nothing at this instance
    /// [REL-3] gives `None` alone.
    pub(super) fn clause_outcome<T>(
        &mut self,
        context: FunctionContext<'_, '_>,
        (place, node, kept): (RelationPlace, NodeId, &crate::NodePath),
        bindings: &HashMap<DeclarationId, LocalBinding>,
        (shadow, active): (Option<Shadow>, Result<T, CheckStop>),
        moved: &mut Vec<MovedClause>,
    ) -> Result<Option<T>, CheckStop> {
        let judged = Judged {
            check_context: context.check_context,
            bindings: Some(bindings),
            node,
            postcondition: (place == RelationPlace::Postcondition).then_some(context.function),
        };
        let function = context.function.id;
        match self.decided(judged, shadow, active)? {
            Decided::Active(value) => Ok(Some(value)),
            Decided::Inactive(_) => {
                self.deactivate(function, place, kept);
                Ok(None)
            }
            Decided::Moves(stop) => {
                moved.push(self.moved_clause(function, place, kept, (stop, false))?);
                Ok(None)
            }
        }
    }

    /// Notes that the relation of `function` in `place` kept under `node`
    /// states nothing at this instance [REL-3].
    pub(super) fn deactivate(&self, function: crate::semantic::model::FunctionId, place: RelationPlace, node: &crate::NodePath) {
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .deactivate(function, place, node);
    }

    /// The relation of `function` in `place` kept under `node`, which the new
    /// checker alone judges: `stop` is what a function it does not decide
    /// reports, and `recorded` says that the active checker still has records
    /// of what the relation reads.
    pub(super) fn moved_clause(
        &self,
        function: crate::semantic::model::FunctionId,
        place: RelationPlace,
        node: &crate::NodePath,
        (stop, recorded): (super::super::SemanticUnsupported, bool),
    ) -> Result<MovedClause, CheckStop> {
        let mut contracts = self.types.contracts.lock().unwrap_or_else(PoisonError::into_inner);
        let kept = contracts
            .move_clause(function, place, node, recorded)
            .and_then(|contract| Some((contract.formed.clone().ok()?, contract.subscripts.clone())));
        let Some((relation, subscripts)) = kept else {
            return Err(CheckStop::Unsupported(stop));
        };
        Ok(MovedClause {
            place,
            node: node.clone(),
            relation,
            subscripts,
            stop,
        })
    }

    /// The premise a certificate's step writes at `premise`, formed anew: the
    /// comparison, or the values a named step writes [PRF-1, PRF-2]. The
    /// certificate's own judgment rejects one that does not form, and one a
    /// concrete instance's types do not admit is inactive there [REL-3].
    pub(super) fn shadow_premise(&self, site: RelationSite<'_>, premise: NodeId) -> Result<Option<Shadow>, CheckStop> {
        if self.types.declarations.rule_set() != crate::RuleSet::Draft {
            return Ok(None);
        }
        let met = RefCell::default();
        let tree = &self.types.declarations.tree;
        let environment = Environment { types: &*self.types, site: &site, met: Some(&met) };
        let formed = match tree.first_child_with(premise, Production::AtomList)? {
            Some(list) => form_atoms(&tree.children_with(list, Production::Atom)?, &environment).map(|_| ()),
            None => form_with_text(premise, &environment, &mut WrittenText::default()).map(|_| ()),
        };
        // The certificate rejects a step that does not form [PRF-1], and
        // REF-4 is defined before it.
        let draft = match &formed {
            Err(FormationFailure::Rangeless { node, base }) => Some(DraftStop {
                stop: self.rangeless(node, *base),
                node: node.clone(),
                earlier: &[],
                typing: false,
            }),
            _ => None,
        };
        let preceded = match &formed {
            Err(FormationFailure::Preceded { node, whole, .. }) => Some(self.implicit_read(node, *whole)),
            _ => None,
        };
        Ok(Some(Shadow {
            formed: formed.is_ok(),
            record: None,
            draft,
            preceded,
            inactive: !self.at_symbolic_instance(&site) && matches!(formed, Err(FormationFailure::Refused { .. })),
            unformed: false,
            limit: match formed {
                Err(FormationFailure::Unsupported { node, .. }) => Some(node),
                _ => None,
            },
            met: met.into_inner(),
        }))
    }

    /// Judges the reads of the step's premise at `judged.node` where no active
    /// form of what it names or states is there to judge them with: the step
    /// is the new checker's, which asks only for the values.
    pub(super) fn judge_premise_reads(&mut self, site: RelationSite<'_>, judged: Judged<'_>) -> Result<(), CheckStop> {
        let Some(mut shadow) = self.shadow_premise(site, judged.node)? else {
            return Ok(());
        };
        // No active form is there to reject a reference or a run read whole.
        if let Some(stop) = shadow.preceded.take() {
            return Err(stop);
        }
        // The certificate rejects a premise that does not form.
        if !shadow.formed && shadow.limit.is_none() {
            return recorded(Some(shadow), Ok(()));
        }
        self.judge_reads(judged, &shadow.met)
    }

    /// Judges what the relation or definition at `judged.node` reads by the
    /// rules the relation formation does not ask, in source order: a binding
    /// a use has consumed [OWN-17], a reference that is no longer valid
    /// [REF-2], and a field the writing module has no access to [MOD-5]. What
    /// a name of a definition reads is judged at the definition.
    ///
    /// The switch to the draft's rules (#480) runs this for every relation.
    fn judge_reads(&mut self, judged: Judged<'_>, met: &[Met]) -> Result<(), CheckStop> {
        let mut root = None;
        for read in met {
            match read {
                Met::Root { place, declaration } => {
                    root = None;
                    if !self.types.declarations.below(judged.node, *place)? {
                        continue;
                    }
                    let Some(local) = judged.bindings.and_then(|bindings| bindings.get(declaration)) else {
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

    /// Judges each field a type invariant of `declaration` selects
    /// [`Self::judge_reads`]: its binder is its one root, and is live.
    pub(super) fn judge_invariant_access(
        &self,
        check_context: &CheckContext<'_>,
        declaration: DeclarationId,
        node: NodeId,
        shadow: Option<&Shadow>,
    ) -> Result<(), CheckStop> {
        let check_context = CheckContext {
            writing_module: self
                .types
                .declarations
                .resolved
                .declaration(declaration)
                .and_then(crate::DeclarationRecord::module),
            ..*check_context
        };
        let judged = Judged { check_context: &check_context, bindings: None, node, postcondition: None };
        for read in shadow.iter().flat_map(|shadow| &shadow.met) {
            self.judge_access(judged, read)?;
        }
        Ok(())
    }

    fn judge_access(&self, judged: Judged<'_>, read: &Met) -> Result<(), CheckStop> {
        let Met::Field { suffix, nominal, variant, field, name } = read else {
            return Ok(());
        };
        if !self.types.declarations.below(judged.node, *suffix)? {
            return Ok(());
        }
        self.types
            .reject_inaccessible_field(judged.check_context, *nominal, *variant, *field, name, *suffix)
    }

    /// Judges the contract definition written as `expression`, which the
    /// active formation gave `stop` for, by the new formation: where it has a
    /// value in a requirement or in a postcondition, or reaches a compiler
    /// limit in one, its reads are judged and the stop its clauses report is
    /// given; `None` where neither has a value of it.
    pub(super) fn definition_stop(
        &mut self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        stop: &CheckStop,
    ) -> Result<Option<super::super::SemanticUnsupported>, CheckStop> {
        // Only a postcondition reads a value at entry, so a refusal at one
        // site does not show that the definition has no value at the other.
        let formations = [Site::Requires, Site::Ensures].map(|site| {
            self.value_failure_in(definition_site(context, bindings, site), expression)
        });
        let limited = |failure: &Option<FormationFailure>| matches!(failure, Some(FormationFailure::Unsupported { .. }));
        let Some((failure, met)) = formations
            .iter()
            .find(|(failure, _)| failure.is_none())
            .or_else(|| formations.iter().find(|(failure, _)| limited(failure)))
        else {
            let rangeless = formations.iter().find_map(|(failure, _)| match failure {
                Some(FormationFailure::Rangeless { node, base }) => Some(self.rangeless(node, *base)),
                _ => None,
            });
            return Err(match rangeless {
                Some(stop) => stop,
                None => match self.definition_not_formed(
                    &definition_site(context, bindings, Site::Requires),
                    formations.map(|(failure, _)| failure),
                    stop,
                ) {
                    Some(stop) => stop,
                    None => return Ok(None),
                },
            });
        };
        self.judge_reads(
            Judged {
                check_context: context.check_context,
                bindings: Some(bindings),
                node: expression,
                postcondition: None,
            },
            met,
        )?;
        if let CheckStop::Unsupported(stop) = stop {
            return Ok(Some(stop.clone()));
        }
        let at = match failure {
            Some(FormationFailure::Unsupported { node, .. }) => self
                .types
                .declarations
                .tree
                .node_with_path(node)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
            _ => expression,
        };
        self.types
            .declarations
            .unsupported_at(UnsupportedSemanticFeature::UnjudgedClause, at)
            .map(Some)
    }

    /// The draft's rejection of a contract definition the new formation gives
    /// no value in a requirement nor in a postcondition, for the active one's
    /// `stop` that says no more than that it is not formed: [TYPE-7]'s of a
    /// reference or a run read whole, else [REL-5]'s of a refused form. The
    /// place is the requirement `site`, whose roots a definition reads
    /// [REL-3]. A form refused at a concrete instance alone states nothing
    /// there, and is not rejected.
    fn definition_not_formed(
        &self,
        site: &RelationSite<'_>,
        failures: [Option<FormationFailure>; 2],
        stop: &CheckStop,
    ) -> Option<CheckStop> {
        let CheckStop::Issue(issue) = stop else {
            return None;
        };
        // A read at entry is refused in a requirement for the entry former
        // [MSR-3], so what it lacks shows in a postcondition.
        if issue.unformed.is_some() || matches!(issue.rule, SemanticRule::Type7 | SemanticRule::Msr3) {
            let read_whole = failures.iter().find_map(|failure| match failure {
                Some(FormationFailure::Preceded { node, whole, .. }) => Some(self.implicit_read(node, *whole)),
                _ => None,
            });
            if read_whole.is_some() {
                return read_whole;
            }
        }
        issue.unformed?;
        // How a definition of too many nodes is made smaller is chosen where
        // a clause names it.
        let refused = |failure: &Option<FormationFailure>| {
            matches!(failure, Some(FormationFailure::Refused { reason, .. }) if *reason != Refusal::TooManyNodes)
        };
        if !self.at_symbolic_instance(site) || !failures.iter().all(refused) {
            return None;
        }
        let [failure, _] = failures;
        let draft = self.draft_rejection(site.site, &Err(failure?), None)?;
        Some(draft.stop)
    }

    /// Why the new formation gives the contract definition written as
    /// `expression` no value in a requirement nor in a postcondition; `None`
    /// where it gives one in either.
    pub(super) fn definition_failures(
        &self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<[FormationFailure; 2]> {
        let failure = |site| self.value_failure_in(definition_site(context, bindings, site), expression).0;
        Some([failure(Site::Requires)?, failure(Site::Ensures)?])
    }

    /// Whether the contract definition written as `expression` has no value at
    /// this concrete instance alone, whose types its form does not admit: the
    /// clauses that read it are inactive there [REL-3].
    pub(super) fn definition_inactive(
        &self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> bool {
        !self.at_symbolic_instance(&definition_site(context, bindings, Site::Requires))
            && self
                .definition_failures(context, expression, bindings)
                .is_some_and(|failures| failures.iter().all(|failure| matches!(failure, FormationFailure::Refused { .. })))
    }

    /// Keeps the certificate written after a local invariant of `function`
    /// in the unit's contract table [PRF-1].
    pub(super) fn keep_certificate(&self, function: crate::semantic::model::FunctionId, certificate: WrittenCertificate) {
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_certificate(function, certificate);
    }

    /// Keeps a type invariant's name in the unit's contract table, for a
    /// named step's type lookup [PRF-2].
    pub(super) fn keep_invariant_name(&self, name: TypeInvariantName) {
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .add_invariant_name(name);
    }

    /// Whether the unit's contract table holds each of the `count` invariants
    /// the type `nominal` declares, inactive ones included.
    pub(super) fn holds_invariants(&self, nominal: NominalId, count: usize) -> bool {
        self.types
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .invariants(nominal)
            .len()
            == count
    }

    /// Keeps a contract's or an invariant's relation `new`, formed at
    /// `node`, in the unit's contract table, keyed by `selector` where it is
    /// given: a function's under its id, a type invariant's under the type
    /// its binder is a value of [REL-3]. A range clause that a concrete
    /// instance of a generic function leaves inactive is owed nowhere and
    /// holds nowhere, so the table keeps its node alone, for a certificate's
    /// step that names it [PRF-1]. A type invariant that a concrete instance of
    /// its generic struct leaves inactive is kept and marked so, for the
    /// ordinals of the struct's others.
    fn keep_contract(
        &self,
        site: &RelationSite<'_>,
        node: NodeId,
        selector: Option<&CheckedPostconditionSelector>,
        new: &Result<Formed<Read>, FormationFailure>,
        text: &WrittenText,
    ) {
        let tree = &self.types.declarations.tree;
        let Ok(path) = tree.path(node) else {
            return;
        };
        let inactive = matches!(new, Err(FormationFailure::Refused { .. })) && !self.at_symbolic_instance(site);
        if inactive
            && self.is_range(node)
            && let Some(function) = site.function
        {
            let mut contracts = self.types.contracts.lock().unwrap_or_else(PoisonError::into_inner);
            contracts.add_inactive(function.id, path.clone());
            return;
        }
        let contract = |result_list: bool| Contract {
            node: selector.map_or(path, |selector| &selector.block).clone(),
            route: selector.and_then(|selector| selector.route).map(|route| route.tag),
            ordinal: selector.map_or(0, |selector| selector.ordinal),
            result_list,
            spelling: relation_spelling(tree, node),
            range: self.is_range(node),
            inactive: inactive && site.site == Site::TypeInvariant,
            moved: false,
            formed: new.clone().map_err(|failure| format!("{failure:?}")),
            type_bound: text.type_bound.clone(),
            reads: text.reads.clone(),
            names: text.names.clone(),
            subscripts: text.subscripts.clone(),
            payloads: text.payloads.clone(),
        };
        let mut contracts = self.types.contracts.lock().unwrap_or_else(PoisonError::into_inner);
        let clause = match site.site {
            Site::Requires => ClauseKind::Requires,
            Site::Ensures => ClauseKind::Ensures,
            Site::HeaderInvariant => ClauseKind::HeaderInvariant,
            Site::LocalInvariant => ClauseKind::LocalInvariant,
            Site::TypeInvariant => {
                if let Some(nominal) = site.declaring() {
                    contracts.add_invariant(nominal, contract(false));
                }
                return;
            }
        };
        if let Some(function) = site.function {
            contracts.add(function.id, clause, contract(function.result_list.is_some()));
        }
    }

    /// What a test's recording keeps of the relation at `node`, formed `new`
    /// at its own site and `elsewhere` at the others.
    fn recorded_relation(
        &self,
        site: RelationSite<'_>,
        node: NodeId,
        new: Result<Formed<Read>, FormationFailure>,
        type_bound: Option<Box<Bound<Read>>>,
        elsewhere: Vec<(Site, Result<Formed<Read>, FormationFailure>)>,
    ) -> Recorded {
        let tree = &self.types.declarations.tree;
        let range = self.is_range(node);
        let home = site.function.and_then(|function| {
            match self
                .types
                .declarations
                .declaration_home(function.declaration)?
            {
                (crate::PackageKey::Standard, module) => {
                    Some((module.join("::"), function.name.clone()))
                }
                _ => None,
            }
        });
        Recorded {
            site: site.site,
            home,
            range,
            spelling: relation_spelling(tree, node),
            node: tree.path(node).ok().cloned(),
            new,
            type_bound,
            elsewhere,
        }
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
            GenericParameter::Type { declaration, .. } => substitution.type_argument(*declaration).is_none_or(|ty| {
                matches!(ty, CheckedType::Generic(_) | CheckedType::GenericInt(_) | CheckedType::GenericFloat(_))
            }),
            GenericParameter::Const { .. } | GenericParameter::Function { .. } => true,
        })
    }

    /// The draft's [REL-5] rejection of a relation `new` refuses, located at
    /// the smallest node that fails its condition. A formed relation, or one
    /// that stops at a compiler limit, a compiler failure or an earlier rule,
    /// has none: the active outcome stands for it.
    fn draft_rejection(
        &self,
        site: Site,
        new: &Result<Formed<Read>, FormationFailure>,
        oversized: Option<Oversized>,
    ) -> Option<DraftStop> {
        let (node, reason, pending) = match new {
            Err(FormationFailure::Untyped { node, operand }) => {
                return Some(DraftStop {
                    stop: self.untyped(node, *operand),
                    node: node.clone(),
                    earlier: &[],
                    typing: true,
                });
            }
            Err(FormationFailure::Rangeless { node, base }) => {
                return Some(DraftStop {
                    stop: self.rangeless(node, *base),
                    node: node.clone(),
                    earlier: &[],
                    typing: false,
                });
            }
            Err(FormationFailure::Refused { node, reason }) => (node, *reason, None),
            Err(FormationFailure::Pending(read)) => {
                let SemanticLocation::SourceNode(node, _) = &read.read;
                (node, Refusal::PendingSpawnResult, Some(read))
            }
            _ => return None,
        };
        let tree = &self.types.declarations.tree;
        let Some(refused) = tree.node_with_path(node) else {
            return Some(DraftStop {
                stop: CheckStop::Compiler(super::super::SemanticCompilerFailure::InvalidCanonicalTree),
                node: node.clone(),
                earlier: &[],
                typing: false,
            });
        };
        let place = match site {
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
        let stop = self.types.declarations.issue_value(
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
        );
        Some(DraftStop {
            stop,
            node: node.clone(),
            earlier: reason.earlier_rules(),
            typing: false,
        })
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
        let (Ok(name), Ok(written)) = (tree.source_spelling(pbase), tree.source_spelling(place)) else {
            return invalid();
        };
        let steps = written.strip_prefix(&name).unwrap_or_default();
        let kind = match whole {
            ReadWhole::Reference => SemanticIssueKind::MissingDereference {
                mechanical_fix: writer_references::dereference_before(&name, steps),
            },
            ReadWhole::RangeReference => SemanticIssueKind::MissingDereference {
                mechanical_fix: writer_references::run_in_relation(&writer_references::referent(&name)),
            },
            ReadWhole::Run => SemanticIssueKind::RangeReferentUse {
                mechanical_fix: writer_references::run_in_relation(&written),
            },
            ReadWhole::Pages => SemanticIssueKind::RangeReferentUse {
                mechanical_fix: writer_references::pages_in_relation(&written),
            },
        };
        self.types.declarations.issue_value(SemanticRule::Type7, place, kind)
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
    /// meets no row, as the active formation words it: `operand` is the type
    /// the row takes there and the type found.
    pub(super) fn untyped(&self, node: &crate::NodePath, operand: Option<(CheckedType, CheckedType)>) -> CheckStop {
        let invalid = CheckStop::Compiler(super::super::SemanticCompilerFailure::InvalidCanonicalTree);
        let Some(at) = self.types.declarations.tree.node_with_path(node) else {
            return invalid;
        };
        let Some((expected, found)) = operand else {
            return self.types.declarations.issue_value(SemanticRule::Op7, at, SemanticIssueKind::invalid_operation());
        };
        let named = |ty| self.types.checked_value_name(CheckedMode::Own, ty);
        match (named(expected), named(found)) {
            (Ok(expected), Ok(found)) => {
                self.types
                    .declarations
                    .issue_value(SemanticRule::Type5, at, SemanticIssueKind::type_mismatch(expected, found))
            }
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
                | Production::ClauseExpr
                | Production::Relation
                | Production::AffineExpr
                | Production::CompareOp)
        )
    };
    let parts = tree
        .children(node)
        .map(|children| children.iter().copied().filter(relation).collect::<Vec<_>>())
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
    /// The new formation of the relation at `node` in `site`'s environment,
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

    /// Why the new formation gives the expression at `node` no value in
    /// `site`'s environment, as a clause that names its definition reads it;
    /// `None` where it gives one.
    fn value_failure_in(&self, site: RelationSite<'_>, node: NodeId) -> (Option<FormationFailure>, Vec<Met>) {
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

    /// The new formation of the values a named certificate step writes, in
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

impl Checker<'_, '_> {
    /// The new formation of one non-range postcondition, in the context its
    /// selector gives its result names [FN-9].
    pub(super) fn shadow_postcondition(
        &self,
        context: FunctionContext<'_, '_>,
        selector: &CheckedPostconditionSelector,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<Shadow> {
        if !recording::active() && self.types.declarations.rule_set() != crate::RuleSet::Draft {
            return None;
        }
        let records = self.types.declarations.resolved.postconditions();
        let index = records
            .iter()
            .position(|record| record.block == selector.block)?;
        let datums = self
            .types
            .postcondition_result_datums(&records[index], context.function, selector)
            .ok()?;
        let check_context = CheckContext {
            active_postcondition: Some(super::PostconditionCheckContext {
                record: index,
                result_type: selector.result_type,
            }),
            active_result_datums: &datums,
            ..*context.check_context
        };
        let tree = &self.types.declarations.tree;
        let clause = tree.node_with_path(&selector.block)?;
        let expression = tree.relation(clause).ok()??;
        // A postcondition is keyed by its block and carries its route.
        self.shadow_contract(
            RelationSite {
                site: Site::Ensures,
                check_context: &check_context,
                function: Some(context.function),
                bindings: Some(bindings),
                iterations: None,
                binder: None,
            },
            expression,
            Some(selector),
        )
    }
}

struct Environment<'env, 'unit> {
    types: &'env TypeContext<'unit>,
    site: &'env RelationSite<'env>,
    /// Where the roots and selections the formation reaches are kept, for
    /// [`Checker::judge_reads`].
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

    fn used(&self, node: NodeId, roles: &[LexicalUseRole]) -> Option<(DeclarationId, DeclarationClass)> {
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
        let (declaration, _) = self.used(ty, &[LexicalUseRole::Type, LexicalUseRole::TypeArgument])?;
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
            return Err(Unanswered::Refused(Refusal::NoSuchStep));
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
                    self.meet(Met::Field { suffix, nominal, variant: None, field: ordinal, name: name.to_owned() });
                    StepForm::Field(
                        u32::try_from(ordinal).unwrap_or(u32::MAX),
                        fields[ordinal].ty,
                    )
                })
                .ok_or(Unanswered::Refused(Refusal::NoSuchStep)),
            _ => Err(Unanswered::Refused(Refusal::NoSuchStep)),
        }
    }

    /// A payload step: a field of a variant the value's type declares
    /// [REL-2].
    fn payload(&self, suffix: NodeId, ty: CheckedType, variant: &str, name: &str) -> Result<StepForm, Unanswered> {
        let CheckedType::Nominal(nominal) = ty else {
            return Err(Unanswered::Refused(Refusal::NoSuchStep));
        };
        let CheckedNominalKind::Enum { variants } = &self
            .types
            .nominal(nominal)
            .map_err(|_| Unanswered::Malformed)?
            .kind
        else {
            return Err(Unanswered::Refused(Refusal::NoSuchStep));
        };
        let variant = variants
            .iter()
            .find(|candidate| candidate.name == variant)
            .ok_or(Unanswered::Refused(Refusal::NoSuchStep))?;
        let ordinal = variant
            .fields
            .iter()
            .position(|field| field.name == name)
            .ok_or(Unanswered::Refused(Refusal::NoSuchStep))?;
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
            .ok_or(Unanswered::Refused(Refusal::NoSuchStep))?;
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
/// ones it takes [OP-7], as the active checker judges a call or an infix
/// operation.
fn typed_row(row: &GoalOperation, operands: &[CheckedType]) -> Result<(), Unanswered> {
    let (count, admitted) = match row {
        GoalOperation::Integer {
            operation,
            operand_type,
        } => (operation.operand_count(), operation.accepts_operand_type(*operand_type)),
        GoalOperation::Float {
            operation,
            operand_type,
        } => (
            operation.operand_count(),
            matches!(operand_type, CheckedType::Float(_) | CheckedType::GenericFloat(_)),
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
        return Err(Unanswered::Untyped(Untyped::Extra(count)));
    }
    if operands.len() < count || !admitted {
        return Err(Unanswered::Untyped(Untyped::Row));
    }
    for (position, found) in operands.iter().copied().enumerate() {
        let expected = match row {
            GoalOperation::Integer {
                operation,
                operand_type,
            } => operation.argument_type(*operand_type, position),
            GoalOperation::Float { operand_type, .. } => Some(*operand_type),
            GoalOperation::NumericConversion { source, .. } | GoalOperation::Reinterpret { source, .. } => Some(source.ty()),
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
    /// domain holds for every operand [REL-2], which [FN-8] admits in a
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
                return selected_row(row).map(CallForm::Domain).ok_or(Unanswered::Malformed);
            }
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Defined,
                ..
            } => return selected_row(row).map(CallForm::Domain).ok_or(Unanswered::Malformed),
            _ => {}
        }
        // A row whose domain does not hold for every operand, or that is not
        // pure, is no value of a relation.
        if !Checker::clause_admits_row(row) {
            return Err(Unanswered::Refused(Refusal::NotAValue));
        }
        Ok(CallForm::Apply {
            row: selected_row(row).ok_or(Unanswered::Malformed)?,
            result: self.result_type(row)?,
        })
    }

    /// The type of a row's result at its selected types, as the active
    /// checker types the call; a checked row's `Result` is the one it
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
                    ConstOperation::Divide | ConstOperation::Remainder => Sum::term(Root::DerivedConst(id, ty)),
                }
            }
        })
    }

    /// The operation a named call applies, at the types [OP-2] selects: the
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
            (_, Root::Bound(_) | Root::ConstGeneric(..) | Root::DerivedConst(..) | Root::Const(_)) => {
                (!entry).then_some(Version::AtPoint)
            }
            (Site::Requires, _) => (!entry).then_some(Version::Entry),
            (Site::Ensures, Root::Result(_) | Root::Routed { .. }) => (!entry).then_some(Version::Exit),
            // [MSR-3] a postcondition reads a reference parameter whose row
            // writes it at two versions, and every other parameter at its
            // one version at entry; the entry former names the first kind.
            (Site::Ensures, Root::Parameter(ordinal)) => {
                let function = self.site.function?;
                let parameter = function.parameters.get(usize::try_from(*ordinal).ok()?)?;
                match (entry, super::ensures::parameter_has_exit_state(function, parameter)) {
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
        self.used(pbase, &VALUE_ROLES).map(|(declaration, _)| declaration)
    }

    fn pending_read(&self, pbase: NodeId) -> Option<super::super::kernel::relation::PendingRead> {
        self.types.declarations.pending_read(self.site.check_context, pbase, &VALUE_ROLES)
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
            let datum = Checker::active_result_datum(self.site.check_context, &spelling)
                .ok_or(unbound)?;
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
        self.types.declarations.declaration_spelling(declaration).ok()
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
            let (single, double) = if one { (1.0_f32, 1.0_f64) } else { (0.0_f32, 0.0_f64) };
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
        let no_step = Unanswered::Refused(Refusal::NoSuchStep);
        // A reference not yet followed by `^` selects no value to step
        // below, which [TYPE-7] rejects.
        let unselected = Unanswered::Preceded("TYPE-7");
        match tree.place_suffix(suffix).map_err(|_| Unanswered::Malformed)? {
            PlaceSuffix::Dereference => match selected {
                Selected::Holder { ty, range } => {
                    self.meet(Met::Referent);
                    Ok(StepForm::Referent(if range { Selected::Run(ty) } else { Selected::Value(ty) }))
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
                Selected::Value(ty) if self.types.draft_range_kind(ty) == Some(false) => Err(Unanswered::Rangeless(ty)),
                _ => Err(no_step),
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
                let following = next
                    .and_then(|next| match tree.place_suffix(next).ok()? {
                        PlaceSuffix::Member(member) if member.variant.is_none() => {
                            self.member_name(member.field)
                        }
                        _ => None,
                    });
                match selected {
                    Selected::Value(
                        CheckedType::Window {
                            shape: WindowShape::Paged,
                            ..
                        },
                    ) if name == "pages" && following.as_deref() == Some("len") => {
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
                            // [OP-14] a measure written on a boxed window
                            // reads the window inside.
                            if let Some(content) = self.box_content(ty)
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
            // [OP-16] the draft's table decides whether a type is an equality
            // type: `Box<T>` is none whatever `T` is, and neither is a type
            // whose declaration removes a capability. Where the table cannot
            // read a part, a type parameter's or a symbolic constant's, the
            // parts below decide at this instance.
            _ if self.types.draft_equality_type(ty) == Some(false) => Parts::Opaque,
            CheckedType::Array { element, length } if !matches!(length, CheckedConst::Value(_)) => {
                match self.types.element_type(element) {
                    Ok(element) if !matches!(self.parts(element), Parts::Opaque) => Parts::Unlisted,
                    _ => Parts::Opaque,
                }
            }
            _ => super::super::kernel::state::Types {
                nominals: &self.types.nominals,
                elements: &self.types.elements,
                derived_consts: &self.types.derived_consts,
                constants: &self.types.checked_constants,
            }
            .parts(ty),
        }
    }

    // The switch to the draft's rules (#480) makes this always false: it
    // drops the method and `limits_nodes`, writes `is True` in the fixtures that state a bare
    // truth value, `kernel/sources/tests/truths.rs` among them.
    fn admits_bare_truth(&self) -> bool {
        self.types.declarations.rule_set() == crate::RuleSet::Active
    }

    fn limits_nodes(&self) -> bool {
        self.types.declarations.rule_set() == crate::RuleSet::Draft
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
        let callee = tree
            .first_child_with(call, Production::Callee)
            .ok()
            .flatten()
            .ok_or(Unanswered::Malformed)?;
        let usage = self
            .types
            .declarations
            .use_at_roles(
                self.site.check_context,
                callee,
                &[LexicalUseRole::IdentifierCallee, LexicalUseRole::OperationCallee],
            )
            .map_err(|_| Unanswered::Malformed)?;
        let ResolvedTarget::Operation(operation) = usage.target() else {
            // A call of a function or a constructor is no value of a
            // relation [REL-2]: a function states its result through its
            // `ensures`.
            return Err(Unanswered::Refused(Refusal::NotAValue));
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
        let inferred = matches!(row, GoalOperation::Integer { .. } | GoalOperation::Float { .. });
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
