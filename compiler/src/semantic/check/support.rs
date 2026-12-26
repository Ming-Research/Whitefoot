use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::syntax::NodeId;
use crate::syntax::terminal::TerminalPredicate;
use crate::{
    DeclarationRole, DeferredUseRole, DependentDeclarationRole, LexicalUseRole,
    SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticLocation, SemanticRule,
    SemanticUnsupported, UnsupportedSemanticFeature,
};

use super::CheckStop;

impl<'unit> DeclarationInventory<'unit> {
    /// Whether `node` is `top` or a node below it.
    pub(super) fn below(&self, top: NodeId, node: NodeId) -> Result<bool, CheckStop> {
        Ok(self.tree.path(node)?.components().starts_with(self.tree.path(top)?.components()))
    }

    pub(super) fn identifier(&self, node: NodeId) -> Result<String, CheckStop> {
        let terminal = self
            .tree
            .direct_token_with(node, TerminalPredicate::Identifier)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        std::str::from_utf8(self.tree.token_bytes(terminal)?)
            .map(str::to_owned)
            .map_err(|_| SemanticCompilerFailure::InvalidSourceEncoding.into())
    }
    pub(super) fn declaration_at(
        &self,
        node: NodeId,
        role: DeclarationRole,
    ) -> Result<&'unit crate::DeclarationRecord, CheckStop> {
        self.resolved
            .declarations_at(node)
            .find(|declaration| declaration.role() == role)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    /// Every declaration of one role at one node, in written order.
    ///
    /// A `let` writes one binder or a parenthesized binder list [GRAM-4], so
    /// this reader answers for both; the single-binder reader above stays the
    /// one every other carrier uses.
    pub(super) fn declarations_at(
        &self,
        node: NodeId,
        role: DeclarationRole,
    ) -> Result<Vec<&'unit crate::DeclarationRecord>, CheckStop> {
        let mut found = self
            .resolved
            .declarations_at(node)
            .filter(|declaration| declaration.role() == role)
            .collect::<Vec<_>>();
        found.sort_by_key(|declaration| declaration.origin().coordinate().start());
        Ok(found)
    }
    pub(super) fn optional_declaration_at(
        &self,
        node: NodeId,
        role: DeclarationRole,
    ) -> Result<Option<&'unit crate::DeclarationRecord>, CheckStop> {
        let mut matches = self
            .resolved
            .declarations_at(node)
            .filter(|declaration| declaration.role() == role);
        let declaration = matches.next();
        if matches.next().is_some() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(declaration)
    }
    pub(super) fn use_at(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        role: LexicalUseRole,
    ) -> Result<&'unit crate::LexicalUseRecord, CheckStop> {
        if role == LexicalUseRole::Type {
            return self.use_at_roles(
                check_context,
                node,
                &[LexicalUseRole::Type, LexicalUseRole::TypeArgument],
            );
        }
        self.use_at_roles(check_context, node, &[role])
    }
    /// Every lexical use of one role at one node, ordered by role ordinal
    /// (source order). The single-use reader above suits the carriers with
    /// one name; a candidate-grammar `const` operation carries two [CONST-1].
    pub(super) fn uses_at_ordered(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        role: LexicalUseRole,
    ) -> Result<Vec<&'unit crate::LexicalUseRecord>, CheckStop> {
        let path = self.tree.path(node)?;
        if let Some(context) = check_context.active_postcondition {
            let record = self
                .resolved
                .postconditions()
                .get(context.record)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let mut uses = record
                .provisional_uses
                .iter()
                .filter(|usage| usage.role() == role && usage.origin().node() == path)
                .collect::<Vec<_>>();
            if !uses.is_empty() {
                uses.sort_by_key(|usage| usage.origin().role_ordinal());
                return Ok(uses);
            }
        }
        let mut uses = self
            .resolved
            .lexical_uses_at(node)
            .filter(|usage| usage.role() == role)
            .collect::<Vec<_>>();
        uses.sort_by_key(|usage| usage.origin().role_ordinal());
        Ok(uses)
    }
    /// [REL-3, PRF-1] Preserve the resolved binding and its own join.
    /// A multiplicity is a direct token of a whole proof step.
    pub(super) fn pending_read(
        &self,
        context: &CheckContext<'_>,
        node: NodeId,
        roles: &[LexicalUseRole],
    ) -> Option<crate::semantic::kernel::relation::PendingRead> {
        let (_, join) = context.pending_reads?.get(&node)?;
        let usage = self.resolved_use_at_roles(context, node, roles).ok()?;
        let crate::ResolvedTarget::Source { declaration, .. } = usage.target() else { return None };
        let declaration = self.resolved.declaration(declaration)?;
        let coordinate = if self.tree.production(node).ok()? == crate::Production::ProofUse {
            let token = *self.tree.direct_identifiers(node).ok()?.first()?;
            self.tree.token_subcoordinate(token, 0, self.tree.token_bytes(token).ok()?.len()).ok()?
        } else {
            self.tree.coordinate(node).ok()?
        };
        Some(crate::semantic::kernel::relation::PendingRead {
            binding: usage.spelling().to_owned(),
            read: SemanticLocation::SourceNode(self.tree.path(node).ok()?.clone(), coordinate),
            declaration: self.node_location(declaration.origin().node()).ok()?,
            declaration_text: self.tree.path_spelling(declaration.origin().node()).ok()?,
            join: join.clone(),
            join_text: self.tree.coordinate_spelling(join.coordinate()).ok()?,
        })
    }

    pub(super) fn use_at_roles(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        roles: &[LexicalUseRole],
    ) -> Result<&'unit crate::LexicalUseRecord, CheckStop> {
        let usage = self.resolved_use_at_roles(check_context, node, roles)?;
        if let Some((rule, join)) = check_context
            .pending_reads
            .and_then(|reads| reads.get(&node))
        {
            let (coordinate, declared_at) = if self.rule_set() == crate::RuleSet::Draft {
                let pending = self.pending_read(check_context, node, roles)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                (pending.read.coordinate(), Some(pending.declaration))
            } else {
                (self.tree.coordinate(node)?, None)
            };
            return self.issue_at(
                *rule,
                node,
                coordinate,
                SemanticIssueKind::PendingSpawnResult {
                    binding: usage.spelling().to_owned(),
                    declared_at,
                    join: join.clone(),
                    mechanical_fix: super::repairs::PENDING_SPAWN,
                },
            );
        }
        Ok(usage)
    }

    /// Lookup for inspecting a declaration before forming an operand.
    /// Only formation checks the operand's availability [INV-1].
    pub(super) fn resolved_use_at_roles(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        roles: &[LexicalUseRole],
    ) -> Result<&'unit crate::LexicalUseRecord, CheckStop> {
        let path = self.tree.path(node)?;
        if let Some(context) = check_context.active_postcondition {
            let record = self
                .resolved
                .postconditions()
                .get(context.record)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if let Some(usage) = record
                .provisional_uses
                .iter()
                .find(|usage| roles.contains(&usage.role()) && usage.origin().node() == path)
            {
                return Ok(usage);
            }
        }
        self.resolved
            .lexical_uses_at(node)
            .find(|usage| roles.contains(&usage.role()))
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    pub(super) fn dependent_declaration_at(
        &self,
        node: NodeId,
        role: DependentDeclarationRole,
    ) -> Result<&'unit crate::DependentDeclarationRecord, CheckStop> {
        self.resolved
            .dependent_declarations_at(node)
            .find(|declaration| declaration.role() == role)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    pub(super) fn deferred_use_at(
        &self,
        node: NodeId,
        role: DeferredUseRole,
    ) -> Result<&'unit crate::DeferredUseRecord, CheckStop> {
        self.resolved
            .deferred_uses_at(node)
            .find(|usage| usage.role() == role)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    /// The rule a rejection cites: `active` under the active specification,
    /// `draft` where the draft states the failed condition in another rule.
    pub(super) fn cited(&self, active: SemanticRule, draft: SemanticRule) -> SemanticRule {
        self.rule_set().select(active, draft)
    }
    /// `issue`, an active rejection of how a relation is written: under the
    /// draft's rules it cites [REL-5] with the relation's place and
    /// `condition`, the ordinal of the condition it fails. A value a
    /// certificate step writes is the step's to form [PRF-1].
    pub(super) fn unformed(&self, issue: SemanticIssue, condition: u32) -> SemanticIssue {
        if self.rule_set() == crate::RuleSet::Active {
            return issue;
        }
        let SemanticLocation::SourceNode(path, _) = &issue.location;
        let mut at = self.tree.node_with_path(path);
        let mut place = None;
        while let Some(node) = at
            && place.is_none()
        {
            let production = self.tree.production(node).ok();
            if production == Some(crate::Production::ProofUse) {
                return SemanticIssue { rule: SemanticRule::Prf1, ..issue };
            }
            place = production.and_then(super::super::Unformed::place);
            at = self.tree.parent(node).ok().flatten();
        }
        // A postcondition's route is refused at a binding of the body that
        // has one of its names.
        let place = place.or(Some(super::super::RelationPlace::Postcondition));
        SemanticIssue {
            rule: SemanticRule::Rel5,
            unformed: Some(super::super::Unformed { place, condition }),
            ..issue
        }
    }
    /// [`Self::unformed`] for a judgment's outcome.
    pub(super) fn formed<T>(&self, judged: Result<T, CheckStop>, condition: u32) -> Result<T, CheckStop> {
        judged.map_err(|stop| match stop {
            CheckStop::Issue(issue) => CheckStop::source_issue(self.unformed(*issue, condition)),
            stop => stop,
        })
    }
    /// Whether the reference `value` holds is no implicit read [TYPE-7] where a
    /// value is required: it names a run, or it is formed there by `&`, and
    /// condition 1 judges a reference binding alone.
    pub(super) fn is_no_implicit_read(&self, value: &super::TypedExpression) -> bool {
        self.names_run(value.mode)
            || self.rule_set() == crate::RuleSet::Draft
                && value.reference_value
                && !matches!(value.expression, crate::semantic::model::CheckedExpression::Binding { .. })
    }
    /// Whether a reference of `mode` is judged as naming a run and no one
    /// value: a position that requires a value of its element type is then no
    /// implicit read [TYPE-7], and `^` gives no such value. The active rules'
    /// judgments do not tell the two apart outside a call's arguments.
    pub(super) fn names_run(&self, mode: crate::semantic::model::CheckedMode) -> bool {
        self.rule_set() == crate::RuleSet::Draft && mode.is_range()
    }
    /// The draft's [TYPE-7] condition 1 at a position that takes an owned
    /// value of type `required`: a reference variable that names one is an
    /// implicit read, not a value of another type. The active specification refuses each as every other
    /// wrong operand there.
    pub(super) fn reject_reference_operand(
        &self,
        node: NodeId,
        value: &super::TypedExpression,
        required: crate::semantic::model::CheckedType,
    ) -> Result<(), CheckStop> {
        if self.rule_set() != crate::RuleSet::Draft
            || !value.reference_value
            || self.is_no_implicit_read(value)
            || value.expression.ty() != required
        {
            return Ok(());
        }
        self.issue_node(
            SemanticRule::Type7,
            node,
            SemanticIssueKind::MissingDereference {
                mechanical_fix: super::repairs::writer_references::dereference(
                    &self.tree.source_spelling(node)?,
                ),
            },
        )
    }
    /// The rule that judges the argument list written at `node` for a
    /// nominal's parameters: [TYPE-5], and under the draft [FN-2] where a
    /// type writes the list and not a construction.
    pub(super) fn nominal_argument_rule(&self, node: NodeId) -> Result<SemanticRule, CheckStop> {
        Ok(if self.tree.production(node)? == crate::Production::Type {
            self.cited(SemanticRule::Type5, SemanticRule::Fn2)
        } else {
            SemanticRule::Type5
        })
    }
    pub(super) fn issue_value(
        &self,
        rule: SemanticRule,
        node: NodeId,
        kind: SemanticIssueKind,
    ) -> CheckStop {
        match (self.tree.path(node), self.tree.coordinate(node)) {
            (Ok(path), Ok(coordinate)) => CheckStop::source_issue(SemanticIssue {
                rule,
                location: SemanticLocation::SourceNode(path.clone(), coordinate),
                kind,
                request: None,
                further: Vec::new(),
                unformed: None,
            }),
            _ => CheckStop::Compiler(SemanticCompilerFailure::InvalidCanonicalTree),
        }
    }
    pub(super) fn issue_node<ResultValue>(
        &self,
        rule: SemanticRule,
        node: NodeId,
        kind: SemanticIssueKind,
    ) -> Result<ResultValue, CheckStop> {
        Err(self.issue_value(rule, node, kind))
    }
    pub(super) fn issue_at<ResultValue>(
        &self,
        rule: SemanticRule,
        node: NodeId,
        coordinate: crate::SyntaxCoordinate,
        kind: SemanticIssueKind,
    ) -> Result<ResultValue, CheckStop> {
        let path = self.tree.path(node)?.clone();
        Err(CheckStop::source_issue(SemanticIssue {
            rule,
            location: SemanticLocation::SourceNode(path, coordinate),
            kind,
            request: None,
            further: Vec::new(),
            unformed: None,
        }))
    }
    /// One node a rejection payload names, with its complete source extent,
    /// so the driver can print it as a position rather than as a path.
    pub(super) fn node_location(
        &self,
        path: &crate::NodePath,
    ) -> Result<SemanticLocation, CheckStop> {
        let node = self
            .tree
            .node_with_path(path)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(SemanticLocation::SourceNode(
            path.clone(),
            self.tree.coordinate(node)?,
        ))
    }
    /// The source text of `path` on one line, quoted, with its line.
    pub(super) fn quoted(&self, path: &crate::NodePath) -> String {
        let text = self.tree.path_spelling(path).unwrap_or_default();
        let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
        match self.tree.source_line(path) {
            Ok((_, line)) => format!("`{text}` (line {line})"),
            Err(_) => format!("`{text}`"),
        }
    }
    pub(super) fn unsupported<ResultValue>(
        &self,
        feature: UnsupportedSemanticFeature,
        node: NodeId,
    ) -> Result<ResultValue, CheckStop> {
        Err(CheckStop::Unsupported(self.unsupported_at(feature, node)?))
    }

    /// The stop `unsupported` gives, for a caller that may not need it.
    pub(super) fn unsupported_at(
        &self,
        feature: UnsupportedSemanticFeature,
        node: NodeId,
    ) -> Result<SemanticUnsupported, CheckStop> {
        let node = SemanticLocation::SourceNode(
            self.tree.path(node)?.clone(),
            self.tree.coordinate(node)?,
        );
        Ok(SemanticUnsupported { feature, node })
    }
}
