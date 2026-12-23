//! [MOD-7] interface and implementation correspondence.
//!
//! A definition repeats its interface declaration's complete signature and
//! contract. The two headers are compared as normalized token streams: every
//! resolved name becomes its target identity, so a type written through an
//! alias, through a qualified path or directly is one token; generic and
//! contract-local binders, a range clause's variables and an FN-9 route's
//! binder among them, become their ordinal of declaration, which renames them
//! consistently, also where a generic names the suffix of `0_T` or `1_T`; a
//! use of a contract `define` of one atom becomes that atom, so the erased
//! sharing such a `define` writes is not compared; parameter and result
//! labels and a range clause's own name keep their spellings; and `doc`
//! entries are not part of a header.

use std::collections::{HashMap, HashSet};

use crate::syntax::terminal::{TerminalPredicate, is_generic_numeric_literal};
use crate::syntax::{FinalizedExtent, FinalizedTopology, NodeId};
use crate::{DeclarationId, Production};

use super::super::{
    DeclarationRecord, DeclarationRole, LexicalUseRecord, PostconditionResolutionRecord,
    ResolutionCompilerFailure, ResolutionIssue, ResolutionIssueKind, ResolutionRule,
    ResolvedTarget,
};

/// One normalized header token.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Token {
    Open(Production),
    Close,
    /// A fixed terminal or literal, by exact spelling.
    Text(Vec<u8>),
    /// A name with no binding record: a label, field or selector name.
    Name(String),
    /// A resolved use of a declaration outside the header.
    Use(ResolvedTarget),
    /// A generic or contract-local binder, by declaration ordinal.
    Binder(usize),
    /// A use of such a binder.
    BinderUse(usize),
}

/// The byte range and source of one terminal, the key records are read by.
type Coordinate = (u32, u64);

/// What one binder ordinal belongs to. An FN-9 route binder is no
/// declaration, so the coordinate of its `fieldbind` candidate names it.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum BinderKey {
    Declaration(DeclarationId),
    Route(Coordinate),
}

/// Per-header state: binder ordinals and the expansion of every contract
/// `define` seen so far.
#[derive(Default)]
struct Scope {
    binders: HashMap<BinderKey, usize>,
    expansions: HashMap<DeclarationId, Vec<Token>>,
}

impl Scope {
    /// Gives `key` the next ordinal of this header.
    fn bind(&mut self, key: BinderKey) -> usize {
        let ordinal = self.binders.len();
        self.binders.insert(key, ordinal);
        ordinal
    }
}

struct Tables<'a> {
    topology: &'a FinalizedTopology,
    classified: &'a crate::ClassifiedBundle,
    direct: Vec<Vec<usize>>,
    uses: HashMap<Coordinate, &'a LexicalUseRecord>,
    declarations: HashMap<Coordinate, &'a DeclarationRecord>,
    /// The `fieldbind` candidates of the FN-9 routes.
    route_binders: HashSet<Coordinate>,
    /// Each use of such a candidate, by the candidate's coordinate.
    route_uses: HashMap<Coordinate, Coordinate>,
}

/// Checks every interface declaration against its definition [MOD-7] and
/// returns the first difference, in definition source order.
pub(super) fn check_correspondence<'a>(
    topology: &'a FinalizedTopology,
    classified: &'a crate::ClassifiedBundle,
    declarations: &'a [DeclarationRecord],
    uses: impl Iterator<Item = &'a LexicalUseRecord>,
    postconditions: &[PostconditionResolutionRecord],
    pairs: &[(usize, usize)],
    function_nodes: &HashMap<DeclarationId, NodeId>,
) -> Result<Option<ResolutionIssue>, ResolutionCompilerFailure> {
    if pairs.is_empty() {
        return Ok(None);
    }
    let mut direct = vec![Vec::new(); topology.nodes.len()];
    for (index, terminal) in topology.terminals.iter().enumerate() {
        let owner = terminal
            .owner
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        direct
            .get_mut(owner.index())
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
            .push(index);
    }
    let key = |coordinate: crate::SyntaxCoordinate| {
        (coordinate.source().ordinal(), coordinate.start().value())
    };
    let mut route_binders = HashSet::new();
    let mut route_uses = HashMap::new();
    for record in postconditions {
        for field in &record.fields {
            let binder = key(field.candidate.origin.coordinate());
            route_binders.insert(binder);
            route_uses.extend(
                record
                    .selector_uses
                    .iter()
                    .filter(|usage| usage.spelling == field.candidate.spelling)
                    .map(|usage| (key(usage.origin.coordinate()), binder)),
            );
        }
    }
    let tables = Tables {
        topology,
        classified,
        direct,
        uses: uses
            .map(|usage| (key(usage.origin().coordinate()), usage))
            .collect(),
        declarations: declarations
            .iter()
            .map(|declaration| (key(declaration.origin().coordinate()), declaration))
            .collect(),
        route_binders,
        route_uses,
    };
    let mut issues = Vec::new();
    for (interface, definition) in pairs {
        let (Some(interface_node), Some(definition_node)) = (
            function_nodes.get(&declarations[*interface].id()),
            function_nodes.get(&declarations[*definition].id()),
        ) else {
            return Err(ResolutionCompilerFailure::InvalidRoleShape);
        };
        let expected = tables.header(*interface_node)?;
        let written = tables.header(*definition_node)?;
        if expected != written {
            issues.push(ResolutionIssue {
                rule: ResolutionRule::Mod7,
                origin: declarations[*definition].origin().clone(),
                kind: ResolutionIssueKind::Correspondence {
                    spelling: declarations[*definition].spelling().to_owned(),
                    reason: "the definition repeats its interface declaration's complete signature and contract: equal parameters, results, generics, effect row and clauses, compared by resolved identity",
                },
            });
        }
    }
    issues.sort_by_key(|issue| {
        let coordinate = issue.origin().coordinate();
        (coordinate.source().ordinal(), coordinate.start().value())
    });
    Ok(issues.into_iter().next())
}

impl Tables<'_> {
    /// The normalized header of one `fn_decl`: every child and terminal up to
    /// its closing `;`, its `doc` entry or its body.
    fn header(&self, function: NodeId) -> Result<Vec<Token>, ResolutionCompilerFailure> {
        let mut tokens = Vec::new();
        let mut scope = Scope::default();
        self.walk(function, true, &mut tokens, &mut scope)?;
        Ok(tokens)
    }

    /// Records one contract `define` [FN-8]. A `define` whose expression is
    /// one atom is erased sharing: a use compares as that atom, or as that
    /// place under the use's suffixes, so writing it in place instead
    /// corresponds. A `define` of a compound expression can only be named,
    /// so it compares as a binder with its expression.
    fn define(
        &self,
        node: NodeId,
        tokens: &mut Vec<Token>,
        scope: &mut Scope,
    ) -> Result<(), ResolutionCompilerFailure> {
        let terminals = self.direct.get(node.index()).map_or(&[][..], Vec::as_slice);
        let binder = terminals
            .iter()
            .find_map(|terminal| {
                let token = self.classified.tokens().get(*terminal)?.token();
                self.declarations
                    .get(&(token.id().source().ordinal(), token.id().start().value()))
            })
            .ok_or(ResolutionCompilerFailure::InvalidRoleShape)?;
        let expression = self
            .child(node, Production::Expr)
            .ok_or(ResolutionCompilerFailure::InvalidRoleShape)?;
        let children = self
            .topology
            .node_children(expression)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        if let [atom] = children
            && self
                .topology
                .node(*atom)
                .is_some_and(|record| record.production == Production::Atom)
        {
            let mut expansion = Vec::new();
            self.walk(*atom, false, &mut expansion, scope)?;
            scope.expansions.insert(binder.id(), expansion);
            return Ok(());
        }
        let ordinal = scope.bind(BinderKey::Declaration(binder.id()));
        tokens.push(Token::Open(Production::ContractDefine));
        tokens.push(Token::Binder(ordinal));
        self.walk(expression, false, tokens, scope)?;
        tokens.push(Token::Close);
        Ok(())
    }

    fn child(&self, node: NodeId, production: Production) -> Option<NodeId> {
        self.topology
            .node_children(node)?
            .iter()
            .copied()
            .find(|child| {
                self.topology
                    .node(*child)
                    .is_some_and(|record| record.production == production)
            })
    }

    /// The erased `define` a bare atom names, when it names one: an `atom`
    /// whose only content is a `place` of one `pbase` IDENT.
    fn erased_define<'s>(&self, atom: NodeId, scope: &'s Scope) -> Option<&'s Vec<Token>> {
        let children = self.topology.node_children(atom)?;
        let [place] = children else {
            return None;
        };
        let [base] = self.topology.node_children(*place)? else {
            return None;
        };
        self.named_define(*base, scope)
    }

    /// The erased `define` a `pbase` names, when it is one IDENT naming one.
    fn named_define<'s>(&self, base: NodeId, scope: &'s Scope) -> Option<&'s Vec<Token>> {
        if self.topology.node(base)?.production != Production::Pbase
            || !self.topology.node_children(base)?.is_empty()
        {
            return None;
        }
        let terminal = *self.direct.get(base.index())?.first()?;
        let token = self.classified.tokens().get(terminal)?.token();
        let usage = self
            .uses
            .get(&(token.id().source().ordinal(), token.id().start().value()))?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return None;
        };
        scope.expansions.get(&declaration)
    }

    fn start(&self, node: NodeId) -> Result<u64, ResolutionCompilerFailure> {
        match self
            .topology
            .node(node)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
            .extent
        {
            FinalizedExtent::Source { start, .. } => Ok(start.value()),
            FinalizedExtent::BundleRoot => Err(ResolutionCompilerFailure::InvalidCanonicalTree),
        }
    }

    fn walk(
        &self,
        node: NodeId,
        function: bool,
        tokens: &mut Vec<Token>,
        scope: &mut Scope,
    ) -> Result<(), ResolutionCompilerFailure> {
        let record = self
            .topology
            .node(node)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        // A qualified type or group names its declaration through the use
        // its owner carries; only its final TYPEID's use is compared.
        if record.production == Production::TypePath {
            let last = self
                .direct
                .get(node.index())
                .and_then(|terminals| terminals.last().copied())
                .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
            return self.terminal(last, tokens, scope);
        }
        if record.production == Production::ContractDefine {
            return self.define(node, tokens, scope);
        }
        if record.production == Production::Atom
            && let Some(expansion) = self.erased_define(node, scope)
        {
            tokens.extend(expansion.iter().cloned());
            return Ok(());
        }
        // A projection of a `define` of a place, `t.a`, `t[i]` or `t^`, is
        // the same projection of that place written in its stead: `place` is
        // one `pbase` followed by its suffixes.
        if let Some(
            [
                Token::Open(Production::Atom),
                Token::Open(Production::Place),
                place @ ..,
                Token::Close,
                Token::Close,
            ],
        ) = self.named_define(node, scope).map(Vec::as_slice)
        {
            tokens.extend_from_slice(place);
            return Ok(());
        }
        tokens.push(Token::Open(record.production));
        let mut items: Vec<(u64, Result<NodeId, usize>)> = Vec::new();
        for child in self
            .topology
            .node_children(node)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
        {
            items.push((self.start(*child)?, Ok(*child)));
        }
        for terminal in self.direct.get(node.index()).map_or(&[][..], Vec::as_slice) {
            let token = self
                .classified
                .tokens()
                .get(*terminal)
                .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
                .token();
            items.push((token.id().start().value(), Err(*terminal)));
        }
        items.sort_by_key(|(start, _)| *start);
        for (_, item) in items {
            match item {
                Ok(child) => {
                    let production = self
                        .topology
                        .node(child)
                        .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
                        .production;
                    if function && matches!(production, Production::Doc | Production::Stmt) {
                        break;
                    }
                    self.walk(child, false, tokens, scope)?;
                }
                Err(terminal) => {
                    let token = self
                        .classified
                        .tokens()
                        .get(terminal)
                        .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
                    // A function header ends at its `;` or at its body's `{`.
                    if function
                        && (token
                            .terminals()
                            .contains(TerminalPredicate::Fixed(crate::FixedTerminal::Semicolon))
                            || token.terminals().contains(TerminalPredicate::Fixed(
                                crate::FixedTerminal::LeftBrace,
                            )))
                    {
                        break;
                    }
                    self.terminal(terminal, tokens, scope)?;
                }
            }
        }
        tokens.push(Token::Close);
        Ok(())
    }

    fn terminal(
        &self,
        terminal: usize,
        tokens: &mut Vec<Token>,
        scope: &mut Scope,
    ) -> Result<(), ResolutionCompilerFailure> {
        let classified = self
            .classified
            .tokens()
            .get(terminal)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        let token = classified.token();
        let key = (token.id().source().ordinal(), token.id().start().value());
        let spelling = self
            .classified
            .token_bytes(token)
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        // [FORM-5] the TYPEID of `0_T` and `1_T` is a use of its own, two
        // bytes into the literal.
        if is_generic_numeric_literal(spelling)
            && let Some(usage) = self.uses.get(&(key.0, key.1 + 2))
        {
            tokens.push(Token::Text(spelling[..2].to_vec()));
            push_use(usage, tokens, scope);
            return Ok(());
        }
        if let Some(usage) = self.uses.get(&key) {
            push_use(usage, tokens, scope);
            return Ok(());
        }
        if self.route_binders.contains(&key) {
            let ordinal = scope.bind(BinderKey::Route(key));
            tokens.push(Token::Binder(ordinal));
            return Ok(());
        }
        if let Some(ordinal) = self
            .route_uses
            .get(&key)
            .and_then(|binder| scope.binders.get(&BinderKey::Route(*binder)))
        {
            tokens.push(Token::BinderUse(*ordinal));
            return Ok(());
        }
        if let Some(declaration) = self.declarations.get(&key) {
            // Every role is listed, so that a new one does not compile until
            // it says how a header compares it.
            match declaration.role() {
                DeclarationRole::GenericType
                | DeclarationRole::ConstGeneric
                | DeclarationRole::FunctionParameter
                | DeclarationRole::RangeBinder => {
                    let ordinal = scope.bind(BinderKey::Declaration(declaration.id()));
                    tokens.push(Token::Binder(ordinal));
                }
                // A parameter keeps its label, which callers write, and its
                // uses compare by position like a generic binder's.
                DeclarationRole::Parameter => {
                    scope.bind(BinderKey::Declaration(declaration.id()));
                    tokens.push(Token::Name(declaration.spelling().to_owned()));
                }
                // The header's own name, by which the two headers are paired,
                // and a range clause's name, which is not renamed.
                DeclarationRole::Function | DeclarationRole::RangeFact => {
                    tokens.push(Token::Name(declaration.spelling().to_owned()));
                }
                DeclarationRole::Struct
                | DeclarationRole::Enum
                | DeclarationRole::Variant
                | DeclarationRole::Interface
                | DeclarationRole::Binding
                | DeclarationRole::NamedConst
                | DeclarationRole::Let
                | DeclarationRole::LoopLabel
                | DeclarationRole::MatchBinder
                | DeclarationRole::CountedBinder
                | DeclarationRole::AtomicBinder
                | DeclarationRole::Invariant
                | DeclarationRole::TypeInvariantName
                | DeclarationRole::InvariantBinder
                | DeclarationRole::ApartBinder
                | DeclarationRole::Alias => {
                    return Err(ResolutionCompilerFailure::InvalidRoleShape);
                }
            }
            return Ok(());
        }
        let is_name = [
            TerminalPredicate::Identifier,
            TerminalPredicate::TypeIdentifier,
            TerminalPredicate::Label,
            TerminalPredicate::OperationName,
        ]
        .iter()
        .any(|predicate| classified.terminals().contains(*predicate));
        tokens.push(if is_name {
            Token::Name(name(spelling)?)
        } else {
            Token::Text(spelling.to_vec())
        });
        Ok(())
    }
}

fn name(spelling: &[u8]) -> Result<String, ResolutionCompilerFailure> {
    std::str::from_utf8(spelling)
        .map(str::to_owned)
        .map_err(|_| ResolutionCompilerFailure::InvalidNameEncoding)
}

/// Appends what one resolved use compares as.
fn push_use(usage: &LexicalUseRecord, tokens: &mut Vec<Token>, scope: &Scope) {
    if let ResolvedTarget::Source { declaration, .. } = usage.target() {
        if let Some(ordinal) = scope.binders.get(&BinderKey::Declaration(declaration)) {
            tokens.push(Token::BinderUse(*ordinal));
            return;
        }
        // An erased `define` used where `walk` does not expand it, as under
        // `entry` or in `held`, still compares as what it defines. A `define`
        // of one name is that name; any other is bracketed as a `define`.
        // Whether the form is admitted is its own rule's question.
        if let Some(expansion) = scope.expansions.get(&declaration) {
            if let [
                Token::Open(Production::Atom),
                Token::Open(Production::Place),
                Token::Open(Production::Pbase),
                name,
                Token::Close,
                Token::Close,
                Token::Close,
            ] = expansion.as_slice()
            {
                tokens.push(name.clone());
            } else {
                tokens.push(Token::Open(Production::ContractDefine));
                tokens.extend_from_slice(expansion);
                tokens.push(Token::Close);
            }
            return;
        }
    }
    tokens.push(Token::Use(usage.target()));
}
