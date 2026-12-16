//! [WAIT-3] spawns: a `spawn` stands as the call of an expression statement
//! or of an ordinary `let` right-hand side, and its callee waits, takes every
//! argument by value and, for a discarded result, has the drop capability.
//! Every admitted spawn starts a context [WAIT-2]; a call that is not spawned
//! executes in its caller's context.

use crate::syntax::NodeId;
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
        awaits: &mut Vec<crate::semantic::model::CheckedContextAwait>,
    ) -> Result<PendingReads, CheckStop> {
        let mut pending = PendingReads::new();
        for wrapper in statements {
            for call in self.tree.descendants_with(*wrapper, Production::Call)? {
                if self.is_spawn(call)?
                    && let CallPosition::LetRightHandSide(start) = self.call_position(call)?
                {
                    awaits.push(self.bound_join(start, &mut pending)?);
                }
            }
        }
        Ok(pending)
    }

    fn bound_join(
        &self,
        start: NodeId,
        pending: &mut PendingReads,
    ) -> Result<crate::semantic::model::CheckedContextAwait, CheckStop> {
        let invalid = SemanticCompilerFailure::InvalidCanonicalTree;
        let declaration = self
            .declaration_at(start, crate::DeclarationRole::Let)?
            .id();
        let wrapper = self.tree.parent(start)?.ok_or(invalid)?;
        let block = self.tree.parent(wrapper)?.ok_or(invalid)?;
        let siblings = self.tree.children_with(block, Production::Stmt)?;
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
            let path = self.tree.path(later)?;
            for usage in self.resolved.lexical_uses_under(path.components()) {
                if !matches!(usage.target(), crate::ResolvedTarget::Source { declaration: id, .. } if id == declaration)
                {
                    continue;
                }
                let read = self
                    .tree
                    .node_with_path(usage.origin().node())
                    .ok_or(invalid)?;
                if let Some(rule) = self.proof_read_rule(read, later)? {
                    attached.push((read, rule));
                } else {
                    plan.named = true;
                }
            }
            if self.tree.production(statement)? == Production::InvariantStmt {
                continue;
            }
            if plan.named || self.leaves_start_block(later)? {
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
                None => crate::SemanticLocation::SourceNode(
                    self.tree.path(block)?.clone(),
                    self.tree.closing_brace_coordinate(block)?,
                ),
            };
            for (read, rule) in unavailable {
                pending.insert(read, (rule, site.clone()));
            }
        }
        Ok(plan)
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
                        SemanticRule::Range4
                    } else {
                        SemanticRule::Prf1
                    }));
                }
                Production::RangeClause => return Ok(Some(SemanticRule::Range1)),
                Production::ApartClause => return Ok(Some(SemanticRule::Range5)),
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

    /// A transfer to a loop or value initializer inside this later statement
    /// does not leave the block that contains the start.
    fn leaves_start_block(&self, wrapper: NodeId) -> Result<bool, CheckStop> {
        for kind in [Production::ReturnStmt, Production::PropagateLetRhs] {
            if !self.tree.descendants_with(wrapper, kind)?.is_empty() {
                return Ok(true);
            }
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
                        return Ok(true);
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
        Ok(false)
    }
}
