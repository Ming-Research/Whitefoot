use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::syntax::terminal::FixedTerminal;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure,
};

use super::super::super::constant_conversion::integer_value;
use super::super::super::kernel::certificate::Multiplicity;
use super::super::super::kernel::certificate::written::{
    WrittenCertificate, WrittenPremise, WrittenStep,
};
use super::super::super::kernel::relation::Site;
use super::super::super::kernel::relation::{
    DomainSide, FormationFailure, Operand, Read, Root, Version,
};
use super::super::super::model::{
    CheckedMode, CheckedSourceProof, CheckedStatement, CheckedType, CheckedValue, IntegerType,
    NominalId,
};
use super::super::super::range_facts::CheckedApart;
use super::super::relation_formation::{Relation, RelationSite};
use super::super::{
    CheckContext, CheckStop, Checker, EffectSet, FunctionContext, LocalBinding, TypeContext,
};
use super::StatementResult;

impl Checker<'_, '_> {
    /// Forms the local invariant at `node` [REL-3], and keeps the certificate
    /// written after it.
    pub(super) fn check_local_invariant(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<StatementResult, CheckStop> {
        let declaration = self
            .types
            .declarations
            .declaration_at(node, DeclarationRole::Invariant)?;
        let (declaration, name) = (declaration.id(), declaration.spelling().to_owned());
        let node_path = self.types.declarations.tree.path(node)?.clone();
        self.keep_written_certificate(context, node, &name, bindings, None);
        let site = RelationSite {
            site: Site::LocalInvariant,
            check_context: context.check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations: None,
            binder: None,
        };
        let steps = self
            .types
            .declarations
            .tree
            .children_with(node, Production::ProofUse)?;
        match self.form_relation(site, node, None)? {
            Relation::Stated { .. } => {
                for step in steps {
                    self.judge_premise_reads(site, step)?;
                }
            }
            // [REL-3] it owes nothing here and states no fact, and its
            // certificate has no target: the block keeps no statement of it.
            Relation::Inactive => {
                self.body.inactive_invariants.insert(declaration);
            }
        }
        let proof = CheckedSourceProof {
            node_path,
            declaration,
            name,
        };
        Ok(Checker::continuing_statement(
            CheckedStatement::Proof(proof),
            EffectSet::NONE,
        ))
    }

    /// Keeps the separation certificate written on the counted loop's
    /// `apart` clause at `node` [PAR-3], its two iteration names read as one
    /// iteration's binder each, and judges what its steps read.
    pub(super) fn form_apart_certificate(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<CheckedApart, CheckStop> {
        let names = self
            .types
            .declarations
            .declarations_at(node, DeclarationRole::ApartBinder)?;
        let [first, second] = names.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let iterations = Some([first.id(), second.id()]);
        self.keep_written_certificate(context, node, "apart", bindings, iterations);
        let site = RelationSite {
            site: Site::LocalInvariant,
            check_context: context.check_context,
            function: Some(context.function),
            bindings: Some(bindings),
            iterations,
            binder: None,
        };
        for step in self
            .types
            .declarations
            .tree
            .children_with(node, Production::ProofUse)?
        {
            self.judge_premise_reads(site, step)?;
        }
        Ok(CheckedApart {
            node: self.types.declarations.tree.path(node)?.clone(),
        })
    }

    /// Keeps the certificate written after the local invariant at `node` in the
    /// unit's contract table [PRF-1, PRF-2].
    ///
    /// A counted loop's separation certificate is kept the same way, where
    /// `iterations` names its two iterations [PAR-3].
    fn keep_written_certificate(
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
            // A step that cannot be read is kept as a gap, so the certificate is still judged as far as it reaches.
            let written = self
                .written_step(site, step, bindings)
                .unwrap_or_else(|| WrittenStep {
                    node: tree
                        .path(step)
                        .map_or_else(|_| invariant.clone(), Clone::clone),
                    spelling: tree.source_spelling(step).unwrap_or_default(),
                    premise: WrittenPremise::Unread(
                        "its premise, its name's lookup or its multiplicity does not resolve"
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
        self.keep_certificate(context.function.id, certificate);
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
        let premise = step;
        let multiplied = tree.has_fixed(step, FixedTerminal::Times).ok()?;
        let comparison = tree.relation(premise).ok()?.is_some();
        let written = if comparison {
            let (formed, text) = self.form_in(site, premise);
            WrittenPremise::Comparison {
                formed,
                subscripts: text.subscripts,
                payloads: text.payloads,
                shape: self.written_comparison_in(site, premise),
            }
        } else {
            let list = tree
                .first_child_with(premise, Production::AtomList)
                .ok()??;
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
                Some(Operand::Place(_, CheckedType::Nominal(nominal), _)) => self
                    .struct_of(*nominal)
                    .map(|declaration| (declaration, *nominal)),
                _ => None,
            };
            let first_type = match &arguments {
                Ok(operands) => lookup(&operands.values),
                Err(FormationFailure::Pending(_)) => {
                    let context = CheckContext {
                        pending_reads: None,
                        ..*site.check_context
                    };
                    let type_site = RelationSite {
                        check_context: &context,
                        ..site
                    };
                    self.form_atoms_in(type_site, atoms.first_chunk::<1>()?)
                        .ok()
                        .and_then(|first| lookup(&first.values))
                }
                _ => None,
            };
            WrittenPremise::Named {
                name,
                arguments,
                lexical: self.lexical_range_fact(site, premise),
                first_type,
            }
        };
        let multiplicity = if multiplied {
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
    /// function or a range invariant of a loop whose body encloses the step.
    fn lexical_range_fact(
        &self,
        site: RelationSite<'_>,
        premise: NodeId,
    ) -> Option<crate::NodePath> {
        let declaration = self.lexical_fact(site, premise)?;
        let record = self.types.declarations.resolved.declaration(declaration)?;
        let fact = record.origin().node();
        // A loop's `apart` clause is in its header, which its body does not
        // enclose, so the range invariants written beside it are not found.
        let tree = &self.types.declarations.tree;
        let mut clause = premise;
        while !matches!(
            tree.production(clause).ok()?,
            Production::ApartClause | Production::InvariantStmt
        ) {
            clause = tree.parent(clause).ok()??;
        }
        let beside = tree.production(clause).ok()? == Production::ApartClause
            && fact
                .components()
                .starts_with(tree.path(tree.parent(clause).ok()??).ok()?.components());
        (record.role() == DeclarationRole::RangeFact && !beside).then(|| fact.clone())
    }

    /// The declaration a named step's name resolves to in its scope, if any.
    pub(in super::super) fn lexical_fact(
        &self,
        site: RelationSite<'_>,
        premise: NodeId,
    ) -> Option<DeclarationId> {
        let usage = self
            .types
            .declarations
            .use_at(site.check_context, premise, LexicalUseRole::InvariantFact)
            .ok()?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return None;
        };
        Some(declaration)
    }

    /// A multiplied step's multiplicity, as PRF-1 reads it: a binding, read where the step is, or a named const.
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
        let usage = declarations
            .use_at_roles(site.check_context, step, roles)
            .ok()?;
        match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } => Some(match self.types.integer_const(declaration) {
                Some((value, ty)) => Multiplicity::Const {
                    spelling,
                    value,
                    ty: CheckedType::Integer(ty),
                },
                None => Multiplicity::NotInteger { spelling },
            }),
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Value,
            } => {
                let local = bindings.get(&declaration)?;
                if local.mode != CheckedMode::Own {
                    return Some(Multiplicity::NotInteger { spelling });
                }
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
}

impl TypeContext<'_> {
    /// The value and type of the named const `declaration`; `None` where it is
    /// no integer.
    fn integer_const(&self, declaration: DeclarationId) -> Option<(i128, IntegerType)> {
        let constant = self.constant(*self.constants.get(&declaration)?).ok()?;
        match &constant.value {
            CheckedValue::Integer { ty, bits } => Some((integer_value(*ty, *bits), *ty)),
            _ => None,
        }
    }
}
