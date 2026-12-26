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
//! sharing such a `define` writes is not compared; every atom is one token,
//! which both headers number by what the atom holds, so an atom a chain of
//! such `define`s repeats is compared once; parameter and result
//! labels and a range clause's own name keep their spellings; and `doc`
//! entries are not part of a header.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::syntax::terminal::{TerminalPredicate, is_generic_numeric_literal};
use crate::syntax::{FinalizedExtent, FinalizedTopology, NodeId};
use crate::{DeclarationId, Production};

use super::super::{
    DeclarationRecord, DeclarationRole, LexicalUseRecord, PostconditionResolutionRecord,
    ResolutionCompilerFailure, ResolutionIssue, ResolutionIssueKind, ResolutionRule,
    ResolvedTarget,
};

/// One normalized header token.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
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
    /// An atom, by its number among the [`Atoms`] of the two headers.
    Atom(usize),
}

/// The atoms of the two headers of a pair, each numbered once by its tokens,
/// so that equal atoms are one token. An atom below another is one token of
/// it.
#[derive(Default)]
struct Atoms {
    numbers: HashMap<Rc<[Token]>, usize>,
    tokens: Vec<Rc<[Token]>>,
}

impl Atoms {
    fn number(&mut self, tokens: Vec<Token>) -> usize {
        let tokens = Rc::<[Token]>::from(tokens);
        if let Some(number) = self.numbers.get(&tokens) {
            return *number;
        }
        let number = self.tokens.len();
        self.numbers.insert(Rc::clone(&tokens), number);
        self.tokens.push(tokens);
        number
    }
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

/// Per-header state: binder ordinals and the atom of every contract
/// `define` of one atom seen so far, over the atoms of both headers.
struct Scope<'a> {
    binders: HashMap<BinderKey, usize>,
    expansions: HashMap<DeclarationId, usize>,
    atoms: &'a mut Atoms,
}

impl Scope<'_> {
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
        let mut atoms = Atoms::default();
        let expected = tables.header(*interface_node, &mut atoms)?;
        let written = tables.header(*definition_node, &mut atoms)?;
        #[cfg(test)]
        counted::add(
            expected.len()
                + written.len()
                + atoms.tokens.iter().map(|atom| atom.len()).sum::<usize>(),
        );
        if expected != written {
            issues.push(ResolutionIssue {
                rule: classified
                    .source_bundle()
                    .rule_set()
                    .select(ResolutionRule::Mod7, ResolutionRule::Mod15),
                origin: declarations[*definition].origin().clone(),
                kind: ResolutionIssueKind::Correspondence {
                    spelling: declarations[*definition].spelling().to_owned(),
                    reason: "the definition repeats its interface declaration's complete signature and contract: equal parameters, results, generics, effect row and clauses, compared by resolved identity",
                },
                unformed: None,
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
    fn header(
        &self,
        function: NodeId,
        atoms: &mut Atoms,
    ) -> Result<Vec<Token>, ResolutionCompilerFailure> {
        let mut tokens = Vec::new();
        let mut scope = Scope {
            binders: HashMap::new(),
            expansions: HashMap::new(),
            atoms,
        };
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
        scope: &mut Scope<'_>,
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
        let expression = *self
            .topology
            .node_children(node)
            .and_then(|children| children.first())
            .ok_or(ResolutionCompilerFailure::InvalidRoleShape)?;
        if let Some(atom) = self.sole_atom(expression)? {
            let atom = self.atom(atom, scope)?;
            scope.expansions.insert(binder.id(), atom);
            return Ok(());
        }
        let ordinal = scope.bind(BinderKey::Declaration(binder.id()));
        tokens.push(Token::Open(Production::ContractDefine));
        tokens.push(Token::Binder(ordinal));
        self.walk(expression, false, tokens, scope)?;
        tokens.push(Token::Close);
        Ok(())
    }

    /// The atom that is all a definition's `expression` writes: an `expr` of
    /// one child, or the draft's `relation` of one affine factor.
    fn sole_atom(&self, expression: NodeId) -> Result<Option<NodeId>, ResolutionCompilerFailure> {
        let mut node = expression;
        loop {
            let production = self
                .topology
                .node(node)
                .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?
                .production;
            if production == Production::Atom {
                return Ok(Some(node));
            }
            let direct = self.direct.get(node.index()).map_or(&[][..], Vec::as_slice);
            let children = self
                .topology
                .node_children(node)
                .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
            let ([child], []) = (children, direct) else {
                return Ok(None);
            };
            if !matches!(
                production,
                Production::Expr
                    | Production::Relation
                    | Production::AffineExpr
                    | Production::AffineTerm
                    | Production::AffineFactor
            ) {
                return Ok(None);
            }
            node = *child;
        }
    }

    /// The number of the atom at `node`: that of the erased `define` it
    /// names, when it names one.
    fn atom(
        &self,
        node: NodeId,
        scope: &mut Scope<'_>,
    ) -> Result<usize, ResolutionCompilerFailure> {
        if let Some(atom) = self.erased_define(node, scope) {
            return Ok(atom);
        }
        let mut tokens = vec![Token::Open(Production::Atom)];
        self.inside(node, false, &mut tokens, scope)?;
        tokens.push(Token::Close);
        Ok(scope.atoms.number(tokens))
    }

    /// The erased `define` a bare atom names, when it names one: an `atom`
    /// whose only content is a `place` of one `pbase` IDENT.
    fn erased_define(&self, atom: NodeId, scope: &Scope<'_>) -> Option<usize> {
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
    fn named_define(&self, base: NodeId, scope: &Scope<'_>) -> Option<usize> {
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
        scope.expansions.get(&declaration).copied()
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
        scope: &mut Scope<'_>,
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
        if record.production == Production::Atom {
            tokens.push(Token::Atom(self.atom(node, scope)?));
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
        ) = self
            .named_define(node, scope)
            .map(|atom| &*scope.atoms.tokens[atom])
        {
            tokens.extend_from_slice(place);
            return Ok(());
        }
        tokens.push(Token::Open(record.production));
        self.inside(node, function, tokens, scope)?;
        tokens.push(Token::Close);
        Ok(())
    }

    /// Appends the children and terminals of `node`, in source order.
    fn inside(
        &self,
        node: NodeId,
        function: bool,
        tokens: &mut Vec<Token>,
        scope: &mut Scope<'_>,
    ) -> Result<(), ResolutionCompilerFailure> {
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
        Ok(())
    }

    fn terminal(
        &self,
        terminal: usize,
        tokens: &mut Vec<Token>,
        scope: &mut Scope<'_>,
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
fn push_use(usage: &LexicalUseRecord, tokens: &mut Vec<Token>, scope: &Scope<'_>) {
    if let ResolvedTarget::Source { declaration, .. } = usage.target() {
        if let Some(ordinal) = scope.binders.get(&BinderKey::Declaration(declaration)) {
            tokens.push(Token::BinderUse(*ordinal));
            return;
        }
        // An erased `define` used where `walk` does not expand it, as under
        // `entry`, still compares as what it defines. A `define` of one name
        // is that name; any other is bracketed as a `define`. Whether the
        // form is admitted is its own rule's question.
        if let Some(atom) = scope.expansions.get(&declaration) {
            if let [
                Token::Open(Production::Atom),
                Token::Open(Production::Place),
                Token::Open(Production::Pbase),
                name,
                Token::Close,
                Token::Close,
                Token::Close,
            ] = &*scope.atoms.tokens[*atom]
            {
                tokens.push(name.clone());
            } else {
                tokens.push(Token::Open(Production::ContractDefine));
                tokens.push(Token::Atom(*atom));
                tokens.push(Token::Close);
            }
            return;
        }
    }
    tokens.push(Token::Use(usage.target()));
}

/// How many tokens the headers compared on this thread hold.
#[cfg(test)]
mod counted {
    use std::cell::Cell;

    thread_local! {
        static TOKENS: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) fn add(tokens: usize) {
        TOKENS.set(TOKENS.get() + tokens);
    }

    pub(super) fn take() -> usize {
        TOKENS.take()
    }
}

#[cfg(test)]
mod tests {
    use super::counted;
    use crate::{CompilerLimits, ModuleId, SourceInput, SourceRole};

    const ROOT_INTERFACE: &[u8] =
        b"public fn main() -> status: std::process::ExitStatus pure doc \"Runs the program.\";\n";
    const ROOT: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

    /// The header of a function whose contract holds `defines` and bounds the
    /// last of them.
    fn header(defines: &[String]) -> String {
        let lines = defines
            .iter()
            .enumerate()
            .map(|(at, atom)| format!("  define d{at} = {atom};\n"))
            .collect::<String>();
        let last = defines.len() - 1;
        format!(
            "fn at(m: &Array<Array<u64, 4>, 4>, i: u64) -> result: u64 pure contract {{\n{lines}  requires i < 4_u64;\n  requires d{last} < 4_u64;\n}}"
        )
    }

    /// `count` definitions, each after the first an element of `m` at the one
    /// before it, twice.
    fn chain(count: usize) -> Vec<String> {
        let mut defines = vec!["m^[i][i]".to_owned()];
        defines.extend((1..count).map(|at| format!("m^[d{0}][d{0}]", at - 1)));
        defines
    }

    /// Whether the module whose interface and definition have these two
    /// headers is refused for their difference [MOD-15], and how many tokens
    /// were compared.
    fn compared(interface: &[String], definition: &[String]) -> (bool, usize) {
        let limits = CompilerLimits::default();
        let graph = crate::form_module_graph(
            SourceInput::new(
                "modules.wfg",
                b"pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry app = pkg::main;\n",
            ),
            limits,
        )
        .expect("the graph forms");
        let module = |path: &[&str]| {
            graph
                .modules()
                .iter()
                .position(|module| module.path() == path)
                .and_then(ModuleId::from_index)
                .expect("a registered module")
        };
        let public = format!("public {} doc \"Reads.\";\n", header(interface));
        let body = format!("{} {{\n  return i;\n}}\n", header(definition));
        let inputs = [
            SourceInput::new("module.wfm", ROOT_INTERFACE)
                .in_module(module(&[]), SourceRole::Interface),
            SourceInput::new("main.wf", ROOT).in_module(module(&[]), SourceRole::Implementation),
            SourceInput::new("data/module.wfm", public.as_bytes())
                .in_module(module(&["data"]), SourceRole::Interface),
            SourceInput::new("data/at.wf", body.as_bytes())
                .in_module(module(&["data"]), SourceRole::Implementation),
        ];
        counted::take();
        let refused = crate::check_module(&graph, &inputs, "pkg::data", false, limits)
            .err()
            .and_then(|failure| failure.rule_id());
        let tokens = counted::take();
        assert!(tokens > 0, "the two headers are compared: {refused:?}");
        (refused == Some("MOD-15"), tokens)
    }

    /// [MOD-15] each definition of a chain, an element at the one before it
    /// taken twice, adds the same few tokens to the comparison.
    #[test]
    fn a_chain_of_definitions_adds_the_same_tokens_at_each() {
        let mut counts = Vec::new();
        for count in [6, 10, 14, 20, 25] {
            let defines = chain(count);
            let (refused, tokens) = compared(&defines, &defines);
            assert!(!refused, "{count} definitions");
            eprintln!("{count} definitions: {tokens} tokens");
            if let Some((fewer, before)) = counts.last().copied() {
                let (first, first_tokens): (usize, usize) = counts[0];
                assert!(
                    tokens * first <= first_tokens * count,
                    "{tokens} tokens at {count} definitions, {before} at {fewer} and {first_tokens} at {first}"
                );
            }
            counts.push((count, tokens));
        }
    }

    /// [MOD-15] a use of a definition compares as its atom, however far down a
    /// chain it stands: the atom written in place of one use corresponds, and
    /// a chain whose first definition differs does not.
    #[test]
    fn a_use_in_a_chain_compares_as_its_atom() {
        let defines = chain(4);
        for at in 1..4 {
            for place in [
                "m^[{atom}][{name}]",
                "m^[{name}][{atom}]",
                "m^[{atom}][{atom}]",
            ] {
                let mut written = defines.clone();
                written[at] = place
                    .replace("{atom}", &defines[at - 1])
                    .replace("{name}", &format!("d{}", at - 1));
                assert!(!compared(&defines, &written).0, "{written:?}");
                assert!(!compared(&written, &defines).0, "{written:?}");
            }
        }
        for first in ["m^[i][0_u64]", "m^[0_u64][i]", "i"] {
            let mut written = defines.clone();
            written[0] = first.to_owned();
            assert!(compared(&defines, &written).0, "{first}");
            assert!(compared(&written, &defines).0, "{first}");
        }
    }
}
