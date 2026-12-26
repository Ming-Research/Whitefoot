//! [RANGE-1, RANGE-4, RANGE-5] the formation of range clauses, of the
//! `use` steps that instantiate them, and of a counted loop's
//! cross-iteration certificate.
//!
//! A range term is formed here from its syntax and resolved names alone. No
//! read below is executed and no subscript owes [OP-4] where it is written:
//! an instance of a range clause claims each conclusion only where every read
//! that conclusion depends on is defined, its own reads and those of the
//! clause's ranges and guards, each selecting an existing element and each
//! payload step the variant its enum holds; every user of an instance proves
//! that where it uses the conclusion [RANGE-1, RANGE-3].

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

mod aggregate;
mod definitions;
mod vacuous;
use aggregate::RangeOperand;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::syntax::views::PlaceSuffix;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::model::{
    CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedType, CheckedValue, IntegerType,
    MeasureCell, MovedClause, WindowShape,
};
use super::super::postcondition::CheckedPostconditionSelector;
use super::super::range_facts::{
    CheckedApart, CheckedRangeBinder, CheckedRangeClause, CheckedRangePlace,
    CheckedRangePostcondition, CheckedRangeProjection, CheckedRangeRelation, CheckedRangeRoot,
    CheckedRangeRoute, CheckedRangeShape, CheckedRangeStep, CheckedRangeTerm, CheckedRangeUse,
    RangeComparison,
};
use super::super::kernel::relation::recording::Site;
use super::relation_shadow::{Judged, RelationSite, range_formed};
use super::{CheckContext, CheckStop, Checker, FunctionContext, LocalBinding};

/// How a function's type parameters stand in the clauses formed for it
/// [RANGE-1].
#[derive(Clone, Copy, Default, Eq, PartialEq)]
enum RangeGeneric {
    /// A nongeneric function: every type is the written one.
    #[default]
    Exact,
    /// A generic function's symbolic instance: a value or element of a type
    /// parameter is taken as an integer.
    Symbolic,
    /// A concrete instance of a generic function: a value or element whose
    /// type is not an integer is expanded for value equality,
    /// and otherwise leaves the clause stating nothing here.
    Instance,
}

/// The names a range term may read besides the function's own bindings.
#[derive(Default)]
struct RangeNames {
    /// The clause's bound variables formed so far, by position.
    binders: HashMap<DeclarationId, u32>,
    /// A certificate's two iterations.
    iterations: HashMap<DeclarationId, u32>,
    /// Whether the term is formed in a clause's guard or conclusion, and not
    /// in its ranges or as an argument of a `use` step.
    in_relation: bool,
    generic: RangeGeneric,
    /// Set when a term's type leaves the clause stating nothing at this
    /// concrete instance.
    unformed: Cell<bool>,
    /// Typed source reads retained before arithmetic normalization [EFF-5].
    contract_reads: RefCell<Vec<CheckedRangeTerm>>,
}

/// What the suffixes of a range place have selected so far.
#[derive(Clone, Copy)]
enum Selected {
    /// A value of this type.
    Value(CheckedType),
    /// A reference binding not yet followed by `^`.
    Holder { mode: CheckedMode, ty: CheckedType },
    /// The run a range reference or a segment names, of this element type.
    Run(CheckedType),
}

impl Selected {
    fn fixed_length(self) -> Option<u64> {
        match self {
            Self::Value(CheckedType::Array { length, .. }) => length.value(),
            _ => None,
        }
    }
}

impl Checker<'_, '_> {
    /// [RANGE-1] forms one `forall NAME(binders) when guards: conclusions`,
    /// or `None` where it states nothing at this concrete instance.
    pub(super) fn check_range_clause(
        &mut self,
        context: FunctionContext<'_, '_>,
        clause: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Option<CheckedRangeClause>, CheckStop> {
        self.types
            .check_range_referent_places(context.check_context, clause, bindings)?;
        let declaration = self
            .types
            .declarations
            .declaration_at(clause, DeclarationRole::RangeFact)?;
        let name = declaration.spelling().to_owned();
        let declaration = declaration.id();
        let mut names = RangeNames {
            generic: self.range_generic(context),
            ..RangeNames::default()
        };
        let mut binders = Vec::new();
        for binder in self
            .types
            .declarations
            .tree
            .children_with(clause, Production::RangeBinder)?
        {
            let endpoints = self
                .types
                .declarations
                .tree
                .children_with(binder, Production::Atom)?;
            let [start, end] = endpoints.as_slice() else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            // A binder's endpoints see the binders before it and never itself.
            let start = self
                .range_atom(context, *start, bindings, &names)?
                .integer(self, *start, &names)?;
            let end = self
                .range_atom(context, *end, bindings, &names)?
                .integer(self, *end, &names)?;
            let bound = self
                .types
                .declarations
                .declaration_at(binder, DeclarationRole::RangeBinder)?
                .id();
            let position = u32::try_from(binders.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            names.binders.insert(bound, position);
            binders.push(CheckedRangeBinder { start, end });
        }
        if binders.len() > 2 {
            return self.invalid_range(
                SemanticRule::Range1,
                clause,
                "a range clause binds more than two variables",
                "state the fact over at most two bound variables, or split it into facts over fewer",
            );
        }
        let tree = &self.types.declarations.tree;
        let colon = tree
            .direct_token_with(clause, TerminalPredicate::Fixed(FixedTerminal::Colon))?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let colon_start = usize::try_from(tree.token_subcoordinate(colon, 0, 1)?.start().value())
            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        let mut relations = Vec::new();
        for relation in tree.children_with(clause, Production::RangeRelation)? {
            relations.push((relation, tree.byte_range(relation)?.0 < colon_start));
        }
        let mut guards = Vec::new();
        let mut conclusions = Vec::new();
        names.in_relation = true;
        for (relation, is_guard) in relations {
            if is_guard
                && self
                    .types
                    .declarations
                    .tree
                    .has_fixed(relation, FixedTerminal::Unchanged)?
            {
                return self.invalid_range(
                    SemanticRule::Range1,
                    relation,
                    "unchanged occurs in a range guard",
                    "state unchanged as a range postcondition conclusion",
                );
            }
            let formed = self.range_relation(context, relation, bindings, &names)?;
            if is_guard {
                guards.extend(formed);
            } else {
                conclusions.extend(formed);
            }
        }
        if names.unformed.get() {
            self.body.unformed_range_facts.insert(declaration);
            return Ok(None);
        }
        self.reject_vacuous_conclusions(&guards, &conclusions)?;
        Ok(Some(CheckedRangeClause {
            declaration,
            name,
            node: self.types.declarations.tree.path(clause)?.clone(),
            binders,
            guards,
            conclusions,
            contract_reads: names.contract_reads.into_inner(),
            carried: false,
        }))
    }

    /// [RANGE-1, RANGE-2] the range facts a caller takes from this
    /// function's postconditions, in source order: each range postcondition,
    /// which the range judgment owes at the function's exits, and each
    /// [FN-9] relation whose two sides are range terms.
    pub(super) fn check_range_postconditions(
        &mut self,
        context: FunctionContext<'_, '_>,
        selectors: &[CheckedPostconditionSelector],
        bindings: &HashMap<DeclarationId, LocalBinding>,
        moved: &mut Vec<MovedClause>,
    ) -> Result<Vec<CheckedRangePostcondition>, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let mut out = Vec::new();
        for selector in selectors {
            let clause = self
                .types
                .declarations
                .tree
                .node_with_path(&selector.block)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let records = self.types.declarations.resolved.postconditions();
            let index = records
                .iter()
                .position(|record| record.block == selector.block)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let datums = Checker::postcondition_result_datums(&records[index], function, selector);
            let check_context = &CheckContext {
                active_postcondition: Some(super::PostconditionCheckContext {
                    record: index,
                    result_type: selector.result_type,
                }),
                active_result_datums: &datums,
                ..*check_context
            };
            let context = FunctionContext {
                check_context,
                function,
            };
            // [CALL-4] a result list hands back one value whose fields are
            // its ordinals.
            let results: Vec<CheckedType> = if function.results.len() > 1 {
                function
                    .results
                    .iter()
                    .map(|declared| declared.ty)
                    .collect()
            } else {
                Vec::new()
            };
            let route = selector.route.map(|route| CheckedRangeRoute {
                ordinal: selector.ordinal,
                tag: route.tag,
                field: route.field,
                payload: selector.result_type,
            });
            if let Some(range) = self
                .types
                .declarations
                .tree
                .first_child_with(clause, Production::RangeClause)?
            {
                let shadow = self.shadow_contract(
                    RelationSite {
                        site: Site::Ensures,
                        check_context,
                        function: Some(function),
                        bindings: Some(bindings),
                        iterations: None,
                        binder: None,
                    },
                    range,
                    Some(selector),
                );
                let formed = self.check_range_clause(context, range, bindings);
                let settled =
                    self.postcondition_outcome(context, selector, bindings, range_formed(shadow, formed), moved)?;
                if let Some(clause) = settled.flatten() {
                    out.push(CheckedRangePostcondition {
                        clause,
                        route,
                        results: results.clone(),
                        owed: true,
                    });
                }
            } else if let Some(expression) = self
                .types
                .declarations
                .tree
                .first_child_with(clause, Production::ClauseExpr)?
                && let Some(clause) = self.range_relation_clause(context, expression, bindings)?
            {
                out.push(CheckedRangePostcondition {
                    clause,
                    route,
                    results,
                    owed: false,
                });
            }
        }
        Ok(out)
    }

    /// [RANGE-1] forms an [FN-9] relation as a clause without bound
    /// variables, when both of its sides are range terms; `None` otherwise.
    /// The relation stays ordinary entailment's to prove, so a side that is
    /// no range term is no error here.
    pub(super) fn range_relation_clause(
        &mut self,
        context: FunctionContext<'_, '_>,
        expression: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Option<CheckedRangeClause>, CheckStop> {
        let names = RangeNames {
            generic: self.range_generic(context),
            ..RangeNames::default()
        };
        let tree = &self.types.declarations.tree;
        let Some(operator) = tree.first_child_with(expression, Production::ClauseOp)? else {
            return Ok(None);
        };
        if tree
            .first_child_with(operator, Production::CompareOp)?
            .is_none()
        {
            return Ok(None);
        }
        let relation = match self.range_comparison(context, expression, operator, bindings, &names)
        {
            Ok(relation) => relation,
            Err(CheckStop::Issue(_)) => return Ok(None),
            Err(stop) => return Err(stop),
        };
        if names.unformed.get() {
            return Ok(None);
        }
        // An [FN-9] relation declares no fact name, so no `use` step names
        // it [RANGE-4]: the clause carries its function's declaration and an
        // empty name, which no written fact has.
        Ok(Some(CheckedRangeClause {
            declaration: context.function.declaration,
            name: String::new(),
            node: self.types.declarations.tree.path(expression)?.clone(),
            binders: Vec::new(),
            guards: Vec::new(),
            conclusions: relation,
            contract_reads: names.contract_reads.into_inner(),
            carried: false,
        }))
    }

    /// [REF-2] whether a range term may read only through a valid reference.
    /// The draft's [REL-4] says that a guard's or a conclusion's read owes
    /// nothing, and its [REF-2] refuses every use of an invalid reference;
    /// until #2036 settles which holds there, the draft's rules let it pass.
    pub(super) fn range_read_needs_valid_reference(&self, in_relation: bool) -> bool {
        !in_relation || self.types.declarations.rule_set() == crate::RuleSet::Active
    }

    /// How the function's type parameters stand in its range clauses.
    fn range_generic(&self, context: FunctionContext<'_, '_>) -> RangeGeneric {
        let substitution = &context.function.substitution;
        if substitution.is_symbolic() {
            RangeGeneric::Symbolic
        } else if substitution
            .entries()
            .iter()
            .any(|(_, argument)| matches!(argument, super::generics::GenericArgument::Type(_)))
        {
            RangeGeneric::Instance
        } else {
            RangeGeneric::Exact
        }
    }

    /// [RANGE-1] the integer type a value or element of type `ty` gives a
    /// term: a type parameter's is an integer at the symbolic instance, and
    /// a concrete noninteger operand keeps a placeholder until its comparison
    /// expands aggregate equality or leaves the clause stating nothing.
    fn range_integer(ty: CheckedType) -> IntegerType {
        match ty {
            CheckedType::Integer(integer) => integer,
            _ => IntegerType::U64,
        }
    }

    /// [RANGE-5, RANGE-4] forms a counted loop's certificate: two iteration
    /// names and the `use` steps instantiating the range facts `facts` names
    /// with each fact's binder count.
    pub(super) fn check_apart_clause(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        facts: &HashMap<DeclarationId, usize>,
    ) -> Result<CheckedApart, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let iterations = self
            .types
            .declarations
            .declarations_at(node, DeclarationRole::ApartBinder)?;
        let [first, second] = iterations.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        if first.spelling() == second.spelling() {
            return self.invalid_range(
                self.types.declarations.cited(SemanticRule::Range5, SemanticRule::Par3),
                node,
                "a certificate names its two iterations alike",
                "give the two iterations of `apart` distinct names",
            );
        }
        let mut names = RangeNames {
            generic: self.range_generic(context),
            ..RangeNames::default()
        };
        names.iterations.insert(first.id(), 0);
        names.iterations.insert(second.id(), 1);
        let site = RelationSite {
            site: Site::LocalInvariant,
            check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations: Some([first.id(), second.id()]),
            binder: None,
        };
        let judged = |node| Judged { check_context, bindings: Some(bindings), node, postcondition: None };
        let mut uses = Vec::new();
        for step in self
            .types
            .declarations
            .tree
            .children_with(node, Production::ProofUse)?
        {
            // [PRF-1] The draft's certificate also takes a comparison and a
            // multiplied one; the new checker reads them from the written
            // steps, and what they read is judged here.
            if self.types.declarations.rule_set() == crate::RuleSet::Draft {
                let premise = self
                    .types
                    .declarations
                    .tree
                    .first_child_with(step, Production::UsePremise)?
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                if self
                    .types
                    .declarations
                    .tree
                    .first_child_with(premise, Production::AtomList)?
                    .is_none()
                {
                    if self.types.declarations.tree.first_child_with(premise, Production::AffineExpr)?.is_some() {
                        self.judge_premise_reads(site, judged(premise))?;
                    }
                    continue;
                }
            }
            if self
                .types
                .declarations
                .tree
                .has_fixed(step, FixedTerminal::Times)?
            {
                return self.invalid_range(
                    self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                    step,
                    "a certificate step repeats a premise",
                    "write each instance as its own `use NAME(arguments);` step",
                );
            }
            let premise = self
                .types
                .declarations
                .tree
                .first_child_with(step, Production::UsePremise)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let Some(list) = self
                .types
                .declarations
                .tree
                .first_child_with(premise, Production::AtomList)?
            else {
                return self.invalid_range(
                    self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                    step,
                    "a certificate step does not instantiate a range fact",
                    "write `use NAME(arguments);` naming a range fact and one term per bound variable",
                );
            };
            let usage = self.types.declarations.use_at(
                check_context,
                premise,
                LexicalUseRole::InvariantFact,
            )?;
            let ResolvedTarget::Source { declaration, .. } = usage.target() else {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            // [RANGE-1] a use of a fact that states nothing at this concrete
            // instance instantiates nothing, and one of a fact the new
            // checker alone judges is that checker's: only what the step's
            // values read is judged here.
            if self.body.unformed_range_facts.contains(&declaration) {
                self.judge_premise_reads(site, judged(premise))?;
                continue;
            }
            let Some(arity) = facts.get(&declaration).copied() else {
                return self.invalid_range(
                    self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                    premise,
                    "the named fact is not a range fact this loop may use",
                    "name a range `requires` of this function or a range invariant of an enclosing counted loop",
                );
            };
            let atoms = self
                .types
                .declarations
                .tree
                .children_with(list, Production::Atom)?;
            if atoms.len() != arity {
                return self.invalid_range(
                    self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                    premise,
                    "the step gives a different number of terms than the fact has bound variables",
                    "give one term for each bound variable of the fact, in order",
                );
            }
            let mut arguments = Vec::with_capacity(atoms.len());
            for atom in atoms {
                arguments.push(
                    self.range_atom(context, atom, bindings, &names)?
                        .integer(self, atom, &names)?,
                );
            }
            uses.push(CheckedRangeUse {
                node: self.types.declarations.tree.path(step)?.clone(),
                fact: declaration,
                arguments,
            });
        }
        Ok(CheckedApart {
            node: self.types.declarations.tree.path(node)?.clone(),
            uses,
        })
    }

    /// A local proof can instantiate a requirement or an enclosing loop fact.
    pub(super) fn check_local_range_use(
        &mut self,
        context: FunctionContext<'_, '_>,
        step: NodeId,
        premise: NodeId,
        declaration: DeclarationId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Option<CheckedRangeUse>, CheckStop> {
        if self
            .types
            .declarations
            .tree
            .has_fixed(step, FixedTerminal::Times)?
        {
            return self.invalid_range(
                self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                step,
                "a certificate step repeats a premise",
                "write each instance as its own `use NAME(arguments);` step",
            );
        }
        let Some(list) = self
            .types
            .declarations
            .tree
            .first_child_with(premise, Production::AtomList)?
        else {
            return self.invalid_range(
                self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                premise,
                "a range fact needs an instance",
                "write `use NAME(arguments);` with one term per bound variable",
            );
        };
        self.types
            .check_range_referent_places(context.check_context, list, bindings)?;
        if self.body.unformed_range_facts.contains(&declaration) {
            return Ok(None);
        }
        let arity = self
            .body
            .range_facts
            .requirements
            .iter()
            .chain(
                self.body
                    .range_facts
                    .loops
                    .values()
                    .flat_map(|entry| &entry.invariants),
            )
            .find(|clause| clause.declaration == declaration)
            .map(|clause| clause.binders.len());
        let Some(arity) = arity else {
            return self.invalid_range(
                self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                premise,
                "the named fact is not a range fact this proof may use",
                "name a range requirement or a range invariant of an enclosing loop",
            );
        };
        let atoms = self
            .types
            .declarations
            .tree
            .children_with(list, Production::Atom)?;
        if atoms.len() != arity {
            return self.invalid_range(
                self.types.declarations.cited(SemanticRule::Range4, SemanticRule::Prf2),
                premise,
                "the step gives a different number of terms than the fact has bound variables",
                "give one term for each bound variable of the fact, in order",
            );
        }
        let names = RangeNames {
            generic: self.range_generic(context),
            ..RangeNames::default()
        };
        let mut arguments = Vec::new();
        for atom in atoms {
            arguments.push(
                self.range_atom(context, atom, bindings, &names)?
                    .integer(self, atom, &names)?,
            );
        }
        Ok(Some(CheckedRangeUse {
            node: self.types.declarations.tree.path(step)?.clone(),
            fact: declaration,
            arguments,
        }))
    }

    /// The diagnostic one range judgment failure reports [RANGE-3, RANGE-5].
    pub(super) fn range_issue(
        &self,
        issue: &crate::semantic::range_judgment::RangeIssue,
    ) -> CheckStop {
        use crate::semantic::range_judgment::{ApartFailure, RangeIssue};
        let tree = &self.types.declarations.tree;
        // A source spelling with its line, for one access or relation.
        let spell = |path: &crate::NodePath| self.types.declarations.quoted(path);
        let (path, rule, kind) = match issue {
            RangeIssue::Undischarged {
                node,
                fact,
                site,
                relation,
                capacity,
            } => (
                node,
                // [TYPE-11] owns a construction's or leaving edge's failure;
                // a structural ceiling cites RANGE-3 wherever it is reached.
                if capacity.is_none()
                    && matches!(*site, "a construction" | "an atomic leaving edge")
                {
                    SemanticRule::Type11
                } else {
                    SemanticRule::Range3
                },
                SemanticIssueKind::UndischargedRangeFact {
                    fact: fact.clone(),
                    site,
                    missing: match (relation, capacity) {
                        (_, Some(ceiling)) => format!("the derivation reached {ceiling}"),
                        (Some(relation), None) => spell(relation),
                        (None, None) => {
                            "a place the clause names, which the judgment cannot view here"
                                .to_owned()
                        }
                    },
                    mechanical_fix: if capacity.is_some() {
                        "split the obligation: state fewer facts over the storage this site reads, or move part of the work into a callee with its own range requirements"
                    } else {
                        "establish the fact before this site: a range `requires`, a range invariant of the enclosing counted loop, or a guard that excludes the uncovered elements"
                    },
                },
            ),
            RangeIssue::NoSelectedExit { node } => (
                node,
                SemanticRule::Range3,
                SemanticIssueKind::NoSelectedNormalExit {
                    residual: "no selected normal exit",
                    mechanical_fix: super::repairs::NO_SELECTED_RANGE_EXIT,
                },
            ),
            // A checker gap, not a verdict.
            RangeIssue::Unsupported { node, feature } => {
                return match self.types.declarations.node_location(node) {
                    Ok(location) => CheckStop::Unsupported(crate::semantic::SemanticUnsupported {
                        feature: *feature,
                        node: location,
                    }),
                    Err(stop) => stop,
                };
            }
            RangeIssue::Apart { node, failure } => {
                let (pair, mechanical_fix) = match failure {
                    ApartFailure::Overlap {
                        write,
                        other,
                        other_write,
                        unproved,
                        steps,
                    } => {
                        let mut pair = format!(
                            "the write {} and the {} {} of another iteration",
                            spell(write),
                            if *other_write { "write" } else { "read" },
                            spell(other)
                        );
                        if unproved.is_empty() && steps.is_empty() {
                            (
                                pair,
                                "add `use` steps whose instances separate the two accesses, or remove `apart` to leave the loop sequential",
                            )
                        } else {
                            let named = unproved
                                .iter()
                                .map(spell)
                                .chain(
                                    steps
                                        .iter()
                                        .map(|step| format!("what {} requires", spell(step))),
                                )
                                .collect::<Vec<_>>();
                            pair.push_str("; one iteration by itself does not prove ");
                            pair.push_str(&named.join(", nor "));
                            let repair = if steps.is_empty() {
                                super::repairs::APART_UNPROVED_INVARIANT
                            } else {
                                super::repairs::APART_UNPROVED_REQUIREMENT
                            };
                            (pair, repair)
                        }
                    }
                    ApartFailure::Unplaced { access } => (
                        format!(
                            "{} reaches storage another iteration writes, at no one element",
                            spell(access)
                        ),
                        "pass one element or no written storage to the call, or remove `apart` to leave the loop sequential",
                    ),
                    ApartFailure::Use { step, reason } => (
                        format!("the step {}: {reason}", spell(step)),
                        "name a range `requires` or a range invariant of an enclosing loop, with arguments over the loop's own state",
                    ),
                    ApartFailure::Capacity {
                        write,
                        other,
                        ceiling,
                    } => (
                        format!(
                            "the write {} and the access {} reached {ceiling}",
                            spell(write),
                            spell(other)
                        ),
                        "give the certificate fewer accesses to separate: hoist reads that do not depend on the iteration out of the loop",
                    ),
                    ApartFailure::BodyCapacity { fact, ceiling } => (
                        format!(
                            "the proof of {} in one iteration by itself reached {ceiling}",
                            spell(fact)
                        ),
                        super::repairs::APART_BODY_CAPACITY,
                    ),
                };
                (
                    node,
                    self.types.declarations.cited(SemanticRule::Range5, SemanticRule::Par3),
                    SemanticIssueKind::UndischargedApart {
                        pair,
                        disposition: None,
                        mechanical_fix: Some(mechanical_fix.to_owned()),
                    },
                )
            }
        };
        match tree.node_with_path(path) {
            Some(node) => self.types.declarations.issue_value(rule, node, kind),
            None => CheckStop::Compiler(SemanticCompilerFailure::InvalidResolution),
        }
    }

    fn invalid_range<Value>(
        &self,
        rule: SemanticRule,
        node: NodeId,
        reason: &'static str,
        mechanical_fix: &'static str,
    ) -> Result<Value, CheckStop> {
        self.types.declarations.issue_node(
            rule,
            node,
            SemanticIssueKind::InvalidRangeClause {
                reason,
                mechanical_fix,
            },
        )
    }

    /// [RANGE-1] a guard and a conclusion are each one comparison or one
    /// variant relation; an unchanged relation is a postcondition conclusion.
    fn range_relation(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<Vec<CheckedRangeRelation>, CheckStop> {
        if let Some(variant) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::RangeVariant)?
        {
            return self.range_variant(context, node, variant, bindings, names);
        }
        if self
            .types
            .declarations
            .tree
            .has_fixed(node, FixedTerminal::Unchanged)?
        {
            return self.range_unchanged(context, node, bindings, names);
        }
        self.range_comparison(context, node, node, bindings, names)
    }

    /// [RANGE-1] `e is V` or `e is not V` in the guard or conclusion `node`:
    /// e's versioned tag [RANGE-2] compared with V's declaration-order number.
    fn range_variant(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        variant: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<Vec<CheckedRangeRelation>, CheckStop> {
        let expression = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::AffineExpr)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let operand = self.range_expression(context, expression, bindings, names)?;
        let negated = self
            .types
            .declarations
            .tree
            .has_fixed(variant, FixedTerminal::Not)?;
        let name = self
            .types
            .declarations
            .deferred_use_at(variant, crate::DeferredUseRole::TestedVariant)?
            .spelling()
            .to_owned();
        operand.variant_relation(self, node, &name, negated)
    }

    /// [RANGE-1] form opaque identity of one exit selection and its entry selection.
    fn range_unchanged(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<Vec<CheckedRangeRelation>, CheckStop> {
        if context.check_context.active_postcondition.is_none() {
            return self.invalid_range(
                SemanticRule::Range1,
                node,
                "unchanged occurs outside a range postcondition",
                "state unchanged in an ensures forall conclusion",
            );
        }
        let mut selected = node;
        for production in [
            Production::AffineExpr,
            Production::AffineTerm,
            Production::AffineFactor,
            Production::Atom,
            Production::Place,
        ] {
            let children = self.types.declarations.tree.children(selected)?;
            if children.len() != 1
                || self.types.declarations.tree.production(children[0])? != production
                || (production == Production::Place
                    && !self
                        .types
                        .declarations
                        .tree
                        .direct_token_indices(selected)?
                        .is_empty())
            {
                return self.invalid_range(
                    SemanticRule::Range1,
                    node,
                    "unchanged does not follow a single element place",
                    "write an element place followed by unchanged",
                );
            }
            selected = children[0];
        }
        let mut exit = self
            .range_place(context, selected, bindings, names)?
            .into_term();
        let CheckedRangeTerm::Read {
            place,
            projection,
            element,
            ..
        } = &mut exit
        else {
            return self.invalid_range(
                SemanticRule::Range1,
                node,
                "unchanged does not select an element",
                "select an element of a written reference parameter",
            );
        };
        let writable = match place.root {
            CheckedRangeRoot::Binding(binding) => {
                context.function.parameters.iter().any(|parameter| {
                    bindings
                        .get(&parameter.declaration)
                        .is_some_and(|local| local.binding == binding)
                        && super::ensures::parameter_has_exit_state(context.function, parameter)
                })
            }
            _ => false,
        };
        if !writable || matches!(projection.last(), Some(CheckedRangeProjection::Measure(_))) {
            return self.invalid_range(
                SemanticRule::Range1, node,
                "unchanged is not an element projection of a written reference parameter",
                "select an element of a reference parameter whose row writes it; state measures with comparisons",
            );
        }
        projection.push(CheckedRangeProjection::WholeElement);
        *element = IntegerType::U64;
        let mut entry = exit.clone();
        if let CheckedRangeTerm::Read { place, .. } = &mut entry
            && let CheckedRangeRoot::Binding(binding) = place.root
        {
            place.root = CheckedRangeRoot::Entry(binding);
        }
        Ok(vec![CheckedRangeRelation {
            node: self.types.declarations.tree.path(node)?.clone(),
            left: exit,
            comparison: RangeComparison::Equal,
            right: entry,
            projected: false,
        }])
    }

    /// One comparison of two range terms: the `affine_expr` children of
    /// `node` around the `compare_op` under `operator`.
    fn range_comparison(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        operator: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<Vec<CheckedRangeRelation>, CheckStop> {
        let expressions = self
            .types
            .declarations
            .tree
            .children_with(node, Production::AffineExpr)?;
        let [left, right] = expressions.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let operator = self
            .types
            .declarations
            .tree
            .first_child_with(operator, Production::CompareOp)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let [token] = self
            .types
            .declarations
            .tree
            .direct_token_indices(operator)?
        else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let comparison = match self.types.declarations.tree.token_bytes(*token)? {
            b"==" => RangeComparison::Equal,
            b"!=" => RangeComparison::NotEqual,
            b"<" => RangeComparison::Less,
            b"<=" => RangeComparison::LessEqual,
            b">" => RangeComparison::Greater,
            b">=" => RangeComparison::GreaterEqual,
            _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        };
        let left = self.range_expression(context, *left, bindings, names)?;
        let right = self.range_expression(context, *right, bindings, names)?;
        self.range_comparison_operands(context, node, comparison, left, right, names)
    }

    fn range_expression(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        let children = self.types.declarations.tree.children(node)?.to_vec();
        let Some((&first, rest)) = children.split_first() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        if rest.len() % 2 != 0 {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        let first = self.range_product(context, first, bindings, names)?;
        if rest.is_empty() {
            return Ok(first);
        }
        let mut terms = vec![(1_i128, first.integer(self, node, names)?)];
        for pair in rest.as_chunks::<2>().0 {
            let [token] = self.types.declarations.tree.direct_token_indices(pair[0])? else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            let sign = match self.types.declarations.tree.token_bytes(*token)? {
                b"+" => 1_i128,
                b"-" => -1_i128,
                _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
            };
            terms.push((
                sign,
                self.range_product(context, pair[1], bindings, names)?
                    .integer(self, node, names)?,
            ));
        }
        Ok(range_sum(terms).into())
    }

    fn range_product(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        let factors = self
            .types
            .declarations
            .tree
            .children_with(node, Production::AffineFactor)?;
        match factors.as_slice() {
            [factor] => self.range_factor(context, *factor, bindings, names),
            [left, right] => {
                let left_term = self
                    .range_factor(context, *left, bindings, names)?
                    .integer(self, node, names)?;
                let right_term = self
                    .range_factor(context, *right, bindings, names)?
                    .integer(self, node, names)?;
                self.range_multiply(node, left_term, right_term)
            }
            _ => Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        }
    }

    fn range_factor(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        if let Some(nested) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::AffineExpr)?
        {
            return self.range_expression(context, nested, bindings, names);
        }
        if let Some(atom) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Atom)?
        {
            return self.range_atom(context, atom, bindings, names);
        }
        self.invalid_range(
            SemanticRule::Range1,
            node,
            "a range term calls a function",
            "write range terms from literals, consts, integer values, measures and element reads",
        )
    }

    fn range_atom(
        &mut self,
        context: FunctionContext<'_, '_>,
        atom: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        if let Some(literal) = self
            .types
            .declarations
            .tree
            .direct_token_with(atom, TerminalPredicate::Literal)?
        {
            let CheckedValue::Integer { ty, bits } =
                self.types.declarations.parse_literal(atom, literal)?
            else {
                return self.invalid_range(
                    SemanticRule::Range1,
                    atom,
                    "a range term is a literal that is not an integer",
                    "write integer literals with a concrete suffix such as `_u64`",
                );
            };
            return Ok(CheckedRangeTerm::Constant(integer_value(ty, bits)).into());
        }
        if self
            .types
            .declarations
            .tree
            .has_fixed(atom, FixedTerminal::Move)?
        {
            return self.invalid_range(
                SemanticRule::Range1,
                atom,
                "a range term consumes the value it reads",
                "read the value without `move`",
            );
        }
        let Some(place) = self
            .types
            .declarations
            .tree
            .first_child_with(atom, Production::Place)?
        else {
            return self.invalid_range(
                SemanticRule::Range1,
                atom,
                "a range term is a borrow rather than a value",
                "read the value or the element instead of borrowing it",
            );
        };
        let operand = self.range_place(context, place, bindings, names)?;
        // Preserve the already-typed place before range_sum can cancel it
        // or multiply it by zero. Clause erasure changes no alias premise.
        names
            .contract_reads
            .borrow_mut()
            .push(operand.term().clone());
        Ok(operand)
    }

    fn range_place(
        &mut self,
        context: FunctionContext<'_, '_>,
        place: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        self.range_place_with_suffixes(context, place, &[], bindings, names)
    }

    fn range_place_with_suffixes(
        &mut self,
        context: FunctionContext<'_, '_>,
        place: NodeId,
        following_suffixes: &[NodeId],
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let pbase = self
            .types
            .declarations
            .tree
            .first_child_with(place, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let entry = self
            .types
            .declarations
            .tree
            .has_fixed(pbase, FixedTerminal::Entry)?;
        let mut suffixes = self
            .types
            .declarations
            .tree
            .children_with(place, Production::Psuffix)?;
        suffixes.extend_from_slice(following_suffixes);
        // [RANGE-1] a postcondition names a result ordinal through its
        // selector spelling, which resolves to no declaration [FN-9].
        if let Some(spelling) = self
            .types
            .declarations
            .postcondition_selector_spelling(check_context, place)?
        {
            // [FN-9] the routed ordinal's whole-value binder supplies no
            // datum in its own clause.
            let Some((ordinal, ty)) = Checker::active_result_datum(check_context, &spelling) else {
                return self
                    .types
                    .declarations
                    .invalid_postcondition_relation(place);
            };
            return self.range_suffixes(
                context,
                place,
                &suffixes,
                CheckedRangeRoot::Result(ordinal),
                Selected::Value(ty),
                bindings,
                names,
            );
        }
        let usage =
            self.types
                .declarations
                .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        let ResolvedTarget::Source { declaration, class } = usage.target() else {
            return self.invalid_range(
                SemanticRule::Range1,
                place,
                "a range term names something that is not a value",
                "name an integer value, a const, a bound variable or a storage place",
            );
        };
        if let Some(position) = names.binders.get(&declaration) {
            if !suffixes.is_empty() {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            }
            return Ok(CheckedRangeTerm::Bound(*position).into());
        }
        if let Some(position) = names.iterations.get(&declaration) {
            if !suffixes.is_empty() {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            }
            return Ok(CheckedRangeTerm::Iteration(*position).into());
        }
        if let Some(initializer) = self.range_definition(declaration)? {
            return self.range_definition_expression(context, initializer, &suffixes, bindings, names);
        }
        // [MSR-6] const generics are admitted wherever named consts are.
        // Keep a symbolic caller's declaration, not the callee's formal n,
        // so its published relation and the caller's reads share one value.
        if class == DeclarationClass::ConstGeneric && suffixes.is_empty() {
            let ty = self.types.const_generic_type(declaration)?;
            return Ok(
                match context.function.substitution.const_argument(declaration) {
                    Some(super::super::model::CheckedConst::Value(value)) => {
                        CheckedRangeTerm::Constant(integer_value(ty, value))
                    }
                    Some(super::super::model::CheckedConst::Parameter(supplied)) => {
                        CheckedRangeTerm::ConstGeneric {
                            declaration: supplied,
                            ty,
                        }
                    }
                    _ => CheckedRangeTerm::ConstGeneric { declaration, ty },
                }
                .into(),
            );
        }
        if class == DeclarationClass::NamedConst && suffixes.is_empty() {
            let Some(constant) = self.types.constants.get(&declaration).copied() else {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            let constant = self.types.constant(constant)?;
            let CheckedValue::Integer { ty, bits } = &constant.value else {
                return self.invalid_range(
                    SemanticRule::Range1,
                    place,
                    "a range term names a const that is not an integer",
                    "name an integer const",
                );
            };
            return Ok(CheckedRangeTerm::Constant(integer_value(*ty, *bits)).into());
        }
        if class != DeclarationClass::Value {
            return self.invalid_range(
                SemanticRule::Range1,
                place,
                "a range term names something that is not a value",
                "name an integer value, a const, a bound variable or a storage place",
            );
        }
        let Some(local) = bindings.get(&declaration) else {
            return self.invalid_range(
                SemanticRule::Range1,
                place,
                "a range term names a value that is not live here",
                "name a parameter or a value bound before this clause",
            );
        };
        // [OWN-1, REF-2] a range term reads a live binding, and what a
        // reference names only while the reference is valid, by the judgments
        // every other read of a place takes.
        self.types.declarations.require_live(local, place)?;
        if let Some(first) = suffixes.first()
            && matches!(
                self.types.declarations.tree.place_suffix(*first)?,
                PlaceSuffix::Dereference
            )
            && self.range_read_needs_valid_reference(names.in_relation)
        {
            self.check_reference_valid(local, place)?;
        }
        // [RANGE-1] a postcondition reads a by-value parameter at entry,
        // including implicit value-equality projections. Explicit storage
        // paths through a consumed own parameter remain outside the rule.
        if check_context.active_postcondition.is_some()
            && local.mode == CheckedMode::Own
            && !suffixes.is_empty()
        {
            return self.invalid_range(
                SemanticRule::Range1,
                place,
                "a range postcondition reads storage of a parameter the call consumes",
                "take the parameter by reference, or state the fact over a result",
            );
        }
        let selected = match local.mode {
            CheckedMode::Own => Selected::Value(local.ty),
            mode => Selected::Holder { mode, ty: local.ty },
        };
        self.range_suffixes(
            context,
            place,
            &suffixes,
            if entry {
                CheckedRangeRoot::Entry(local.binding)
            } else {
                CheckedRangeRoot::Binding(local.binding)
            },
            selected,
            bindings,
            names,
        )
    }

    /// The term `place` forms from `root`, whose value `selected` describes,
    /// through its written suffixes.
    #[allow(clippy::too_many_arguments)]
    fn range_suffixes(
        &mut self,
        context: FunctionContext<'_, '_>,
        place: NodeId,
        suffixes: &[NodeId],
        root: CheckedRangeRoot,
        mut selected: Selected,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        let mut path = Vec::new();
        let last = suffixes.len();
        let mut index = 0;
        while index < last {
            let suffix = suffixes[index];
            let at_end = index + 1 == last;
            match self.types.declarations.tree.place_suffix(suffix)? {
                PlaceSuffix::Dereference => {
                    let Selected::Holder { mode, ty } = selected else {
                        return self.invalid_range(
                            SemanticRule::Range1,
                            suffix,
                            "a range term dereferences a value that is not a reference",
                            "write `^` only after a reference binding",
                        );
                    };
                    if mode.is_range() {
                        self.types.declarations.check_range_referent(suffix)?;
                    }
                    path.push(CheckedRangeStep::Referent);
                    selected = if mode.is_range() {
                        Selected::Run(ty)
                    } else {
                        Selected::Value(ty)
                    };
                }
                PlaceSuffix::Range { .. } => {
                    return self.invalid_range(
                        SemanticRule::Range1,
                        suffix,
                        "a range term forms a range of elements",
                        "read one element by its index",
                    );
                }
                PlaceSuffix::Index { offset } => {
                    let index_term = self
                        .range_atom(context, offset, bindings, names)?
                        .integer(self, offset, names)?;
                    let base = CheckedRangePlace {
                        root,
                        path: path.clone(),
                        fixed_length: selected.fixed_length(),
                    };
                    let element = match selected {
                        Selected::Run(element) => element,
                        Selected::Value(CheckedType::Array { element, .. })
                        | Selected::Value(CheckedType::Window {
                            element,
                            shape: WindowShape::Slots | WindowShape::Paged,
                            ..
                        })
                        | Selected::Value(CheckedType::Buffer { element }) => {
                            self.types.element_type(element)?
                        }
                        Selected::Value(CheckedType::Segments { element }) => {
                            let element = self.types.element_type(element)?;
                            // [RANGE-1] `s[d][k]` reads element k of segment
                            // d, and `s[d].len` is that segment's length.
                            let Some(&next) = suffixes.get(index + 1) else {
                                return self.invalid_range(
                                    SemanticRule::Range1,
                                    suffix,
                                    "a range term selects a segment without reading it",
                                    "read an element `s[d][k]` or the length `s[d].len`",
                                );
                            };
                            return match self.types.declarations.tree.place_suffix(next)? {
                                PlaceSuffix::Index { offset } => {
                                    let element_index = self
                                        .range_atom(context, offset, bindings, names)?
                                        .integer(self, offset, names)?;
                                    self.range_element_suffixes(
                                        context,
                                        next,
                                        &suffixes[index + 2..],
                                        base,
                                        CheckedRangeShape::Segments,
                                        vec![index_term, element_index],
                                        element,
                                        bindings,
                                        names,
                                    )
                                }
                                PlaceSuffix::Member(_) => {
                                    let name = self.member_name(next)?;
                                    if name != "len" || index + 2 != last {
                                        return self.invalid_range(
                                            SemanticRule::Range1,
                                            next,
                                            "a range term selects a field of a segment",
                                            "read an element `s[d][k]` or the length `s[d].len`",
                                        );
                                    }
                                    Ok(CheckedRangeTerm::SegmentLength {
                                        place: base,
                                        segment: Box::new(index_term),
                                    }
                                    .into())
                                }
                                _ => self.invalid_range(
                                    SemanticRule::Range1,
                                    next,
                                    "a range term dereferences a segment",
                                    "read an element `s[d][k]` or the length `s[d].len`",
                                ),
                            };
                        }
                        _ => {
                            return self.invalid_range(
                                SemanticRule::Range1,
                                suffix,
                                "a range term subscripts a value that is not a run of elements",
                                "subscript an array, a Slots or Paged window, a range reference's run or a Segments value",
                            );
                        }
                    };
                    return self.range_element_suffixes(
                        context,
                        suffix,
                        &suffixes[index + 1..],
                        base,
                        CheckedRangeShape::Run,
                        vec![index_term],
                        element,
                        bindings,
                        names,
                    );
                }
                PlaceSuffix::Member(_) => {
                    let name = self.member_name(suffix)?;
                    if name == "pages"
                        && index + 2 == last
                        && matches!(
                            selected,
                            Selected::Value(CheckedType::Window {
                                shape: WindowShape::Paged,
                                ..
                            })
                        )
                        && matches!(
                            self.types
                                .declarations
                                .tree
                                .place_suffix(suffixes[index + 1])?,
                            PlaceSuffix::Member(_)
                        )
                        && self.member_name(suffixes[index + 1])? == "len"
                    {
                        return Ok(CheckedRangeTerm::Measure {
                            place: CheckedRangePlace {
                                root,
                                path,
                                fixed_length: None,
                            },
                            measure: CheckedMeasure::Pages,
                            shape: CheckedRangeShape::Run,
                        }
                        .into());
                    }
                    if at_end && matches!(name.as_str(), "len" | "cap" | "bytes") {
                        let measure = super::types::measure_named(&name)
                            .expect("admitted measure spelling");
                        let measured = match selected {
                            Selected::Run(_) => measure == CheckedMeasure::Length,
                            Selected::Value(ty) => ty
                                .measured()
                                .is_some_and(|kind| measure.cell(kind) != MeasureCell::Absent),
                            Selected::Holder { .. } => false,
                        };
                        if measured {
                            let shape = match selected {
                                Selected::Value(CheckedType::Segments { .. }) => {
                                    CheckedRangeShape::Segments
                                }
                                _ => CheckedRangeShape::Run,
                            };
                            return Ok(CheckedRangeTerm::Measure {
                                place: CheckedRangePlace {
                                    root,
                                    path,
                                    fixed_length: selected.fixed_length(),
                                },
                                measure,
                                shape,
                            }
                            .into());
                        }
                    }
                    let Selected::Value(value) = selected else {
                        return self.invalid_range(
                            SemanticRule::Range1,
                            suffix,
                            "a range term selects a field of a reference or a run",
                            "dereference the reference with `^` first",
                        );
                    };
                    let (step, ty) = self.range_field(context, value, &name, suffix)?;
                    path.push(step);
                    selected = Selected::Value(ty);
                }
            }
            index += 1;
        }
        match selected {
            Selected::Value(ty) if path.is_empty() => Ok(RangeOperand::typed(
                CheckedRangeTerm::Value(root),
                ty,
                names,
            )),
            _ => self.invalid_range(
                SemanticRule::Range1,
                place,
                "a range term reads a place that is not an integer value, a measure or an element",
                "bind the integer in a `let` before the clause, or read one integer element",
            ),
        }
    }

    /// Resolve an owned field with the same visibility check as ordinary places.
    fn range_field(
        &mut self,
        context: FunctionContext<'_, '_>,
        value: CheckedType,
        name: &str,
        suffix: NodeId,
    ) -> Result<(CheckedRangeStep, CheckedType), CheckStop> {
        if let Some(content) = self.types.box_content(value)? {
            if name == "inner" {
                return Ok((CheckedRangeStep::BoxContent, content));
            }
        } else if let CheckedType::Nominal(nominal) = value
            && let CheckedNominalKind::Struct { fields } = &self.types.nominal(nominal)?.kind
            && let Some((ordinal, field)) = fields
                .iter()
                .enumerate()
                .find(|(_, field)| field.name == name)
        {
            let ty = field.ty;
            self.types.reject_inaccessible_field(
                context.check_context,
                nominal,
                None,
                ordinal,
                name,
                suffix,
            )?;
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            return Ok((CheckedRangeStep::Field(ordinal), ty));
        }
        self.invalid_range(
            SemanticRule::Range1,
            suffix,
            "a range term selects a field the selected type does not declare",
            "select a declared struct field or a Box's `.inner` content",
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn range_element_suffixes(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        suffixes: &[NodeId],
        place: CheckedRangePlace,
        shape: CheckedRangeShape,
        mut indices: Vec<CheckedRangeTerm>,
        mut selected: CheckedType,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        names: &RangeNames,
    ) -> Result<RangeOperand, CheckStop> {
        let mut projection = Vec::new();
        let mut position = 0;
        while position < suffixes.len() {
            let suffix = suffixes[position];
            if let PlaceSuffix::Index { offset } =
                self.types.declarations.tree.place_suffix(suffix)?
            {
                let element = match selected {
                    CheckedType::Array { element, .. }
                    | CheckedType::Window { element, .. }
                    | CheckedType::Buffer { element }
                    | CheckedType::Segments { element } => element,
                    _ => {
                        return self.invalid_range(
                            SemanticRule::Range1,
                            suffix,
                            "a range term subscripts a value that is not indexable",
                            "subscript an array, a window or a Segments value",
                        );
                    }
                };
                let index = self
                    .range_atom(context, offset, bindings, names)?
                    .integer(self, node, names)?;
                projection.push(CheckedRangeProjection::Index(indices.len() as u32));
                indices.push(index);
                selected = if matches!(selected, CheckedType::Segments { .. }) {
                    CheckedType::Buffer { element }
                } else {
                    self.types.element_type(element)?
                };
                position += 1;
                continue;
            }
            if !matches!(
                self.types.declarations.tree.place_suffix(suffix)?,
                PlaceSuffix::Member(_)
            ) {
                return self.invalid_range(
                    SemanticRule::Range1,
                    suffix,
                    "a range term selects below an element with an unsupported step",
                    "select struct fields or Box content, optionally ending in a measure",
                );
            }
            let name = self.member_name(suffix)?;
            if let CheckedType::Nominal(nominal) = selected
                && let CheckedNominalKind::Enum { variants } = &self.types.nominal(nominal)?.kind
            {
                let PlaceSuffix::Member(member) =
                    self.types.declarations.tree.place_suffix(suffix)?
                else {
                    unreachable!()
                };
                if member.variant.is_none() {
                    return self.invalid_range(
                        SemanticRule::Range1,
                        suffix,
                        "a range payload needs its variant",
                        "select `.Variant.field`",
                    );
                }
                let variant_name = self
                    .types
                    .declarations
                    .deferred_use_at(suffix, crate::DeferredUseRole::PayloadVariant)?
                    .spelling();
                let count = variants.len() as u32;
                let Some(variant) = variants.iter().find(|variant| variant.name == variant_name)
                else {
                    return self.invalid_range(
                        SemanticRule::Range1,
                        suffix,
                        "a range payload selects an undeclared variant",
                        "select a declared variant and its field",
                    );
                };
                let tag = variant.tag;
                let Some((ordinal, field)) = variant
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.name == name)
                else {
                    return self.invalid_range(
                        SemanticRule::Range1,
                        suffix,
                        "a range payload selects an undeclared field",
                        "select a field of this variant",
                    );
                };
                selected = field.ty;
                self.types.reject_inaccessible_field(
                    context.check_context,
                    nominal,
                    Some(tag as usize),
                    ordinal,
                    &name,
                    suffix,
                )?;
                projection.push(CheckedRangeProjection::Payload {
                    variant: tag,
                    field: ordinal as u32,
                    variants: count,
                });
                position += 1;
                continue;
            }
            if matches!(self.types.declarations.tree.place_suffix(suffix)?, PlaceSuffix::Member(member) if member.variant.is_some())
            {
                return self.invalid_range(
                    SemanticRule::Range1,
                    suffix,
                    "a variant-qualified field requires an enum",
                    "select a struct field without a variant qualifier",
                );
            }
            if name == "pages"
                && position + 2 == suffixes.len()
                && matches!(
                    selected,
                    CheckedType::Window {
                        shape: WindowShape::Paged,
                        ..
                    }
                )
                && matches!(
                    self.types
                        .declarations
                        .tree
                        .place_suffix(suffixes[position + 1])?,
                    PlaceSuffix::Member(_)
                )
                && self.member_name(suffixes[position + 1])? == "len"
            {
                projection.push(CheckedRangeProjection::Measure(CheckedMeasure::Pages));
                selected = CheckedType::Integer(IntegerType::U64);
                position += 2;
                continue;
            }
            if position + 1 == suffixes.len()
                && selected.measured().is_some()
                && matches!(name.as_str(), "len" | "cap" | "bytes")
            {
                let measure =
                    super::types::measure_named(&name).expect("admitted measure spelling");
                if selected
                    .measured()
                    .is_some_and(|kind| measure.cell(kind) == MeasureCell::Absent)
                {
                    return self.invalid_range(
                        SemanticRule::Range1,
                        suffix,
                        "the selected type has no such measure",
                        "select a measure present in the type's measure table",
                    );
                }
                projection.push(CheckedRangeProjection::Measure(measure));
                selected = CheckedType::Integer(IntegerType::U64);
            } else {
                let (step, ty) = self.range_field(context, selected, &name, suffix)?;
                projection.push(match step {
                    CheckedRangeStep::Field(field) => CheckedRangeProjection::Field(field),
                    CheckedRangeStep::BoxContent => CheckedRangeProjection::BoxContent,
                    CheckedRangeStep::Referent => unreachable!("owned field selection"),
                });
                selected = ty;
            }
            position += 1;
        }
        let element = Self::range_integer(selected);
        Ok(RangeOperand::typed(
            CheckedRangeTerm::Read {
                place,
                shape,
                indices,
                projection,
                element,
                implicit_indices: Vec::new(),
                guarded_from: None,
            },
            selected,
            names,
        ))
    }

    fn member_name(&self, suffix: NodeId) -> Result<String, CheckStop> {
        Ok(self
            .types
            .declarations
            .deferred_use_at(suffix, crate::DeferredUseRole::ProjectedField)?
            .spelling()
            .to_owned())
    }
}

/// The canonical sum of weighted terms: nested sums flatten, constants fold,
/// and a single unit term stands alone.
fn range_sum(terms: Vec<(i128, CheckedRangeTerm)>) -> CheckedRangeTerm {
    let mut constant = 0_i128;
    let mut flat: Vec<(i128, CheckedRangeTerm)> = Vec::new();
    let mut pending = terms;
    while let Some((weight, term)) = pending.pop() {
        match term {
            CheckedRangeTerm::Constant(value) => {
                constant = constant.saturating_add(weight.saturating_mul(value));
            }
            CheckedRangeTerm::Sum {
                terms,
                constant: inner,
            } => {
                constant = constant.saturating_add(weight.saturating_mul(inner));
                for (coefficient, nested) in terms {
                    pending.push((weight.saturating_mul(coefficient), nested));
                }
            }
            other => {
                if let Some(existing) = flat.iter_mut().find(|(_, term)| *term == other) {
                    existing.0 = existing.0.saturating_add(weight);
                } else {
                    flat.push((weight, other));
                }
            }
        }
    }
    flat.retain(|(weight, _)| *weight != 0);
    flat.sort_by(|left, right| left.1.cmp(&right.1));
    if constant == 0 && flat.len() == 1 && flat[0].0 == 1 {
        return flat
            .pop()
            .map(|(_, term)| term)
            .unwrap_or(CheckedRangeTerm::Constant(0));
    }
    if flat.is_empty() {
        return CheckedRangeTerm::Constant(constant);
    }
    CheckedRangeTerm::Sum {
        terms: flat,
        constant,
    }
}

const fn integer_value(ty: IntegerType, bits: u64) -> i128 {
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
