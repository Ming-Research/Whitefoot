//! [WAIT-3] spawns: a `spawn` stands as the call of an expression statement
//! or of an ordinary `let` right-hand side, and its callee waits, takes every
//! argument by value and, for a discarded result, has the drop capability.
//! Every admitted spawn starts a context [WAIT-2]; a call that is not spawned
//! executes in its caller's context.

use crate::semantic::model::{CheckedMovedJoin, CheckedWaiting};
use crate::syntax::NodeId;
use crate::syntax::views::ConditionalAlternative;
use crate::{
    FixedTerminal, Production, SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
    TerminalPredicate,
};

use super::{CheckContext, CheckStop, Checker, DeclarationInventory, FunctionSignature};

/// Where a call stands, read from its parents.
enum CallPosition {
    /// The call of an `expr_stmt`: the statement node.
    ExpressionStatement(NodeId),
    /// The call of an `ordinary_let_rhs`: the `let_stmt` node.
    LetRightHandSide(NodeId),
    /// Anywhere else.
    Other,
}

/// The condition a spawn written anywhere but a statement's own call fails.
const SPAWN_POSITION: &str =
    "a spawn is the call of an expression statement or of an ordinary let right-hand side";

impl DeclarationInventory<'_> {
    pub(super) fn is_spawn(&self, node: NodeId) -> Result<bool, CheckStop> {
        Ok(self
            .tree
            .direct_token_with(node, TerminalPredicate::Fixed(FixedTerminal::Spawn))?
            .is_some())
    }

    fn call_position(&self, call: NodeId) -> Result<CallPosition, CheckStop> {
        let parent = self
            .tree
            .parent(call)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        match self.tree.production(parent)? {
            Production::ExprStmt => Ok(CallPosition::ExpressionStatement(parent)),
            Production::Expr => {
                let Some(owner) = self.tree.parent(parent)? else {
                    return Ok(CallPosition::Other);
                };
                if self.tree.production(owner)? != Production::OrdinaryLetRhs {
                    return Ok(CallPosition::Other);
                }
                let statement = self
                    .tree
                    .parent(owner)?
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                Ok(CallPosition::LetRightHandSide(statement))
            }
            _ => Ok(CallPosition::Other),
        }
    }

    fn invalid_spawn<Value>(&self, node: NodeId, condition: &str) -> Result<Value, CheckStop> {
        self.issue_node(
            SemanticRule::Wait3,
            node,
            SemanticIssueKind::InvalidSpawn {
                condition: condition.to_owned(),
            },
        )
    }
}

impl Checker<'_, '_> {
    /// Reject a spawn written where [WAIT-3] admits none: outside a
    /// statement's own call, including a contract clause and a constant,
    /// which the body check never reaches.
    pub(super) fn check_spawn_positions(&mut self) -> Result<(), CheckStop> {
        for call in self
            .types
            .declarations
            .tree
            .descendants_with(self.types.declarations.tree.root(), Production::Call)?
        {
            if self.types.declarations.is_spawn(call)?
                && matches!(
                    self.types.declarations.call_position(call)?,
                    CallPosition::Other
                )
            {
                return self.types.declarations.invalid_spawn(call, SPAWN_POSITION);
            }
        }
        Ok(())
    }

    /// [WAIT-3] at a spawn whose selected callee waits: the call stands as an
    /// expression statement or an ordinary `let` right-hand side and takes
    /// every argument by value, so the started context shares no storage
    /// with its starter. A discarded result must also have the drop
    /// capability, since the context releases it; a bound one is the
    /// binding's from the join on.
    pub(super) fn check_spawn(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        let (statement, bound) = match self.types.declarations.call_position(node)? {
            CallPosition::ExpressionStatement(statement) => (statement, false),
            CallPosition::LetRightHandSide(statement) => (statement, true),
            CallPosition::Other => {
                return self.types.declarations.invalid_spawn(node, SPAWN_POSITION);
            }
        };
        if let Some(parameter) = signature
            .parameters
            .iter()
            .find(|parameter| parameter.mode.is_reference())
        {
            return self.types.declarations.invalid_spawn(
                node,
                &format!(
                    "every parameter of a spawned callee is a value parameter, and `{}` is a reference parameter",
                    parameter.name
                ),
            );
        }
        if !bound
            && self
                .types
                .linear_release_obligation(check_context, signature.result)?
                .is_some()
        {
            return self.types.declarations.invalid_spawn(
                node,
                "the discarded result of a spawned callee has the drop capability",
            );
        }
        let path = self.types.declarations.tree.path(statement)?.clone();
        self.body.waiting.context_starts.push(path);
        Ok(())
    }

    /// [WAIT-3] every spawn of one body calls a waiting callee: a spawn the
    /// body check did not record as a waiting call names a function, an
    /// operation or a constructor that does not wait, which would start no
    /// context anything could observe.
    pub(super) fn check_spawned_callees_wait(
        &mut self,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        for call in self
            .types
            .declarations
            .tree
            .descendants_with(signature.node, Production::Call)?
        {
            if !self.types.declarations.is_spawn(call)? {
                continue;
            }
            let path = self.types.declarations.tree.path(call)?;
            if self.body.waiting.calls.contains(path) {
                continue;
            }
            return self
                .types
                .declarations
                .invalid_spawn(call, "the callee of a spawn waits");
        }
        Ok(())
    }
}

/// A proof read that precedes delivery, with its owning judgment and the
/// position where the result will be joined. Lookup reports the error in
/// formation order, including the order of a target and its certificate.
pub(super) type PendingReads =
    std::collections::HashMap<NodeId, (SemanticRule, crate::SemanticLocation)>;

impl DeclarationInventory<'_> {
    /// Use resolved source identities before type checking the body. Examining
    /// later statements here does not perform their semantic judgments.
    pub(super) fn plan_joins(
        &self,
        statements: &[NodeId],
        waiting: &mut CheckedWaiting,
    ) -> Result<PendingReads, CheckStop> {
        let mut pending = PendingReads::new();
        for wrapper in statements {
            for call in self.tree.descendants_with(*wrapper, Production::Call)? {
                if self.is_spawn(call)?
                    && let CallPosition::LetRightHandSide(start) = self.call_position(call)?
                {
                    let plan = self.bound_join(start, &mut pending, &mut waiting.moved_joins)?;
                    waiting.context_awaits.push(plan);
                }
            }
        }
        Ok(pending)
    }

    fn bound_join(
        &self,
        start: NodeId,
        pending: &mut PendingReads,
        moved: &mut Vec<CheckedMovedJoin>,
    ) -> Result<crate::semantic::model::CheckedContextAwait, CheckStop> {
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        let declaration = self
            .declaration_at(start, crate::DeclarationRole::Let)?
            .id();
        let wrapper = self.tree.parent(start)?.ok_or(invalid)?;
        let block = self.tree.parent(wrapper)?.ok_or(invalid)?;
        let (siblings, end) = self.tree.statement_block(block, wrapper)?;
        let index = siblings.iter().position(|&s| s == wrapper).ok_or(invalid)?;
        let mut plan = crate::semantic::model::CheckedContextAwait {
            statement: self.tree.path(start)?.clone(),
            before: None,
            named: false,
        };
        let mut unavailable = Vec::new();
        let mut attached = Vec::new();
        let mut join = None;
        for (offset, &later) in siblings[index + 1..].iter().enumerate() {
            let statement = self.tree.only_child(later)?;
            for (read, rule) in self.names_under(declaration, later)? {
                if let Some(rule) = rule {
                    attached.push((read, rule));
                } else {
                    plan.named = true;
                }
            }
            if self.tree.production(statement)? == Production::InvariantStmt {
                continue;
            }
            if plan.named || !self.leaving_transfers(later)?.is_empty() {
                plan.before = Some(u32::try_from(offset + 1).map_err(|_| invalid)?);
                join = Some(self.node_location(self.tree.path(statement)?)?);
                break;
            }
            // This executable statement separates these proofs from any
            // later join. At the joining statement or block end the remaining
            // proofs run after delivery, as do nested proofs in that statement.
            unavailable.append(&mut attached);
        }
        if !unavailable.is_empty() {
            let site = match join {
                Some(site) => site,
                None => crate::SemanticLocation::SourceNode(self.tree.path(block)?.clone(), end),
            };
            for (read, rule) in unavailable {
                pending.insert(read, (rule, site.clone()));
            }
        }
        self.moved_joins(
            declaration,
            wrapper,
            plan.before.map(|n| siblings[index + n as usize]),
            moved,
        )?;
        Ok(plan)
    }

    /// Each use of the binding `declaration` below `wrapper`, with the rule
    /// that owns it where it stands in a proof.
    fn names_under(
        &self,
        declaration: crate::DeclarationId,
        wrapper: NodeId,
    ) -> Result<Vec<(NodeId, Option<SemanticRule>)>, CheckStop> {
        let mut names = Vec::new();
        for usage in self
            .resolved
            .lexical_uses_under(self.tree.path(wrapper)?.components())
        {
            if !matches!(usage.target(), crate::ResolvedTarget::Source { declaration: id, .. } if id == declaration)
            {
                continue;
            }
            let read = self
                .tree
                .node_with_path(usage.origin().node())
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            names.push((read, self.proof_read_rule(read, wrapper)?));
        }
        Ok(names)
    }

    /// The nodes below `wrapper` for which [WAIT-3] joins a strand of its
    /// block before it: each executable use of the strand's binding and each
    /// transfer that leaves the block.
    fn join_sites(
        &self,
        declaration: crate::DeclarationId,
        wrapper: NodeId,
    ) -> Result<Vec<NodeId>, CheckStop> {
        let mut sites = self.leaving_transfers(wrapper)?;
        sites.extend(
            self.names_under(declaration, wrapper)?
                .into_iter()
                .filter_map(|(read, rule)| rule.is_none().then_some(read)),
        );
        Ok(sites)
    }

    /// [OP-5, WAIT-3] the deletions of one conditional's test and one of its
    /// branches with which the strand `wrapper` starts under the binding
    /// `declaration` would be joined after an executable statement it is
    /// joined before. `joined` is the statement it is joined before, `None`
    /// at its block's end.
    fn moved_joins(
        &self,
        declaration: crate::DeclarationId,
        wrapper: NodeId,
        joined: Option<NodeId>,
        moved: &mut Vec<CheckedMovedJoin>,
    ) -> Result<(), CheckStop> {
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        // The start stands in a branch whose statements the deletion puts in
        // the enclosing block.
        let block = self.tree.parent(wrapper)?.ok_or(invalid)?;
        if self.is_conditional(block)?
            && let Some(whole) = self.replaced_statement(block)?
        {
            let delayed = match joined {
                // The statement that delivers to the binding becomes the
                // binding's value, which leaves no block.
                Some(statement) => {
                    self.tree.production(block)? == Production::ValueIf
                        && self
                            .join_sites(declaration, statement)?
                            .into_iter()
                            .try_fold(true, |all, site| {
                                Ok::<_, CheckStop>(
                                    all && self.tree.production(site)? == Production::GiveStmt,
                                )
                            })?
                }
                None => match self.next_executable(whole)? {
                    Some(next) => self.leaving_transfers(next)?.is_empty(),
                    None => false,
                },
            };
            if delayed {
                let keep = self
                    .tree
                    .conditional_blocks(block)?
                    .then_statements
                    .contains(&wrapper);
                for condition_stays in [false, true] {
                    moved.push(CheckedMovedJoin {
                        link: self.link_path(block)?,
                        keep,
                        earlier: false,
                        condition_stays,
                    });
                }
            }
        }
        // The deletion takes away what makes a later statement of the
        // start's block the joining one.
        let Some(joined) = joined else {
            return Ok(());
        };
        let mut links = self.tree.descendants_with(joined, Production::IfStmt)?;
        links.extend(self.tree.descendants_with(joined, Production::ValueIf)?);
        if links.is_empty() {
            return Ok(());
        }
        let sites = self.join_sites(declaration, joined)?;
        let mut below = std::collections::HashMap::<NodeId, usize>::new();
        for &site in &sites {
            let mut current = site;
            loop {
                *below.entry(current).or_default() += 1;
                if current == joined {
                    break;
                }
                current = self.tree.parent(current)?.ok_or(invalid)?;
            }
        }
        let count = |node: NodeId| below.get(&node).copied().unwrap_or(0);
        for link in links {
            if count(link) == 0 {
                continue;
            }
            let blocks = self.tree.conditional_blocks(link)?;
            let alternative = match blocks.alternative {
                ConditionalAlternative::Absent => Vec::new(),
                ConditionalAlternative::Block(statements) => statements,
                ConditionalAlternative::Chain(nested) => vec![nested],
            };
            let replaces_joined = self.replaced_statement(link)? == Some(joined);
            let condition = self
                .tree
                .first_child_with(link, Production::Expr)?
                .ok_or(invalid)?;
            for (keep, kept) in [(true, blocks.then_statements), (false, alternative)] {
                let without_condition = if replaces_joined {
                    let mut first = None;
                    for &statement in &kept {
                        if self.is_executable(statement)? {
                            first = Some(count(statement) == 0);
                            break;
                        }
                    }
                    match first {
                        Some(delayed) => delayed,
                        None => match self.next_executable(joined)? {
                            Some(next) => self.join_sites(declaration, next)?.is_empty(),
                            None => false,
                        },
                    }
                } else {
                    sites.len() - count(link)
                        + kept
                            .iter()
                            .map(|&statement| count(statement))
                            .sum::<usize>()
                        == 0
                };
                // Left as a statement, the condition stands before the kept
                // branch's statements.
                let with_condition =
                    count(condition) == 0 && (replaces_joined || without_condition);
                for (condition_stays, delayed) in
                    [(false, without_condition), (true, with_condition)]
                {
                    if delayed {
                        moved.push(CheckedMovedJoin {
                            link: self.link_path(link)?,
                            keep,
                            earlier: true,
                            condition_stays,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    fn is_conditional(&self, node: NodeId) -> Result<bool, CheckStop> {
        Ok(matches!(
            self.tree.production(node)?,
            Production::IfStmt | Production::ValueIf
        ))
    }

    /// The statement that the branch kept of `link` replaces when its test is
    /// deleted, or `None` for a later link, whose chain keeps the branch as a
    /// block.
    fn replaced_statement(&self, link: NodeId) -> Result<Option<NodeId>, CheckStop> {
        let mut current = link;
        loop {
            current = self
                .tree
                .parent(current)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            if self.is_conditional(current)? {
                return Ok(None);
            }
            if self.tree.production(current)? == Production::Stmt {
                return Ok(Some(current));
            }
        }
    }

    /// The path [`crate::semantic::kernel::redundancy::Condition`] names the
    /// conditional `link` by: a value chain's first link by its `let_stmt`.
    fn link_path(&self, link: NodeId) -> Result<crate::NodePath, CheckStop> {
        let named = match self.replaced_statement(link)? {
            Some(statement) if self.tree.production(link)? == Production::ValueIf => {
                self.tree.only_child(statement)?
            }
            _ => link,
        };
        Ok(self.tree.path(named)?.clone())
    }

    /// Whether a block's statement, or a chain's nested conditional, is
    /// executable [WAIT-3].
    fn is_executable(&self, statement: NodeId) -> Result<bool, CheckStop> {
        Ok(self.tree.production(statement)? != Production::Stmt
            || self.tree.production(self.tree.only_child(statement)?)? != Production::InvariantStmt)
    }

    /// The first executable statement after `wrapper` in its block.
    fn next_executable(&self, wrapper: NodeId) -> Result<Option<NodeId>, CheckStop> {
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        let block = self.tree.parent(wrapper)?.ok_or(invalid)?;
        let (siblings, _) = self.tree.statement_block(block, wrapper)?;
        let index = siblings.iter().position(|&s| s == wrapper).ok_or(invalid)?;
        for &later in &siblings[index + 1..] {
            if self.is_executable(later)? {
                return Ok(Some(later));
            }
        }
        Ok(None)
    }

    fn proof_read_rule(
        &self,
        read: NodeId,
        wrapper: NodeId,
    ) -> Result<Option<SemanticRule>, CheckStop> {
        let mut current = read;
        while current != wrapper {
            match self.tree.production(current)? {
                Production::ProofUse => {
                    let range = self
                        .tree
                        .first_child_with(current, Production::UsePremise)?
                        .map(|premise| self.tree.first_child_with(premise, Production::AtomList))
                        .transpose()?
                        .flatten()
                        .is_some();
                    return Ok(Some(if range {
                        self.cited(SemanticRule::Range4, SemanticRule::Prf2)
                    } else {
                        SemanticRule::Prf1
                    }));
                }
                Production::RangeClause => return Ok(Some(SemanticRule::Range1)),
                Production::ApartClause => return Ok(Some(self.cited(SemanticRule::Range5, SemanticRule::Par3))),
                Production::HeaderInvariant | Production::InvariantStmt => {
                    return Ok(Some(SemanticRule::Inv1));
                }
                _ => {
                    current = self
                        .tree
                        .parent(current)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?
                }
            }
        }
        Ok(None)
    }

    /// The transfers below `wrapper` that leave its block. A transfer to a
    /// loop or value initializer inside `wrapper` does not.
    fn leaving_transfers(&self, wrapper: NodeId) -> Result<Vec<NodeId>, CheckStop> {
        let mut leaving = Vec::new();
        for kind in [Production::ReturnStmt, Production::PropagateLetRhs] {
            leaving.extend(self.tree.descendants_with(wrapper, kind)?);
        }
        for kind in [
            Production::BreakStmt,
            Production::ContinueStmt,
            Production::GiveStmt,
        ] {
            for transfer in self.tree.descendants_with(wrapper, kind)? {
                let label = self
                    .resolved
                    .lexical_uses_at(transfer)
                    .find(|usage| usage.role() == crate::LexicalUseRole::BreakLabel)
                    .map(crate::LexicalUseRecord::target);
                let mut current = transfer;
                loop {
                    current = self
                        .tree
                        .parent(current)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    if current == wrapper {
                        leaving.push(transfer);
                        break;
                    }
                    let owner = self.tree.production(current)?;
                    if kind == Production::GiveStmt {
                        if matches!(owner, Production::ValueMatch | Production::ValueIf) {
                            break;
                        }
                    } else if matches!(owner, Production::LoopStmt | Production::ForStmt) {
                        let Some(crate::ResolvedTarget::Source { declaration, .. }) = label else {
                            break;
                        };
                        if self
                            .optional_declaration_at(current, crate::DeclarationRole::LoopLabel)?
                            .is_some_and(|l| l.id() == declaration)
                        {
                            break;
                        }
                    }
                }
            }
        }
        Ok(leaving)
    }
}
