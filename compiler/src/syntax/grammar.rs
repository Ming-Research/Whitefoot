//! Immutable grammar and strong-LL(2) production data of the active
//! specification and of the redesigned one, whose rules run beside it.
//!
//! This module contains no parser and grants no syntax or semantic authority.
//! Cargo derives its arrays from the two specifications' normative EBNF. The
//! two grammars share one node arena and one `Production` type: a node
//! identity belongs to one of them, and a production's root, its owning rule
//! and the inventories ask which rule set's grammar is meant.

use crate::syntax::terminal::{ALL_TERMINAL_PREDICATES, FixedTerminal, TerminalPredicate};
use crate::RuleSet;

mod generated {
    include!(concat!(env!("OUT_DIR"), "/grammar_tables.rs"));
}

pub use generated::Production;

/// The tables of one grammar that are not in the shared node arena.
///
/// `roots` and `owners` are indexed by [`Production::index`]; a production the
/// grammar does not have is absent from both.
pub(crate) struct GrammarTables {
    productions: &'static [Production],
    roots: &'static [Option<GrammarNodeId>; Production::COUNT],
    owners: &'static [Option<RuleOwner>; Production::COUNT],
    diagnostic_order: &'static [LookaheadPredicate],
    /// The grammar's first decision and its decision count.
    #[cfg_attr(not(test), allow(dead_code))]
    decisions: [usize; 2],
}

fn tables(rules: RuleSet) -> &'static GrammarTables {
    match rules {
        RuleSet::Active => &generated::GRAMMAR_TABLES[0],
        RuleSet::Draft => &generated::GRAMMAR_TABLES[1],
    }
}

/// One grammar's decisions, in source order.
#[cfg(test)]
pub(crate) fn decisions(rules: RuleSet) -> &'static [Decision] {
    let [start, len] = tables(rules).decisions;
    &generated::DECISIONS[start..start + len]
}

/// The numbered rule containing a production's unique definition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuleOwner {
    /// GRAM-2 item grammar.
    Gram2,
    /// GRAM-3 type grammar.
    Gram3,
    /// GRAM-4 statement grammar.
    Gram4,
    /// GRAM-5 expression grammar.
    Gram5,
    /// CONST-1 constant-expression grammar.
    Const1,
    /// CONST-2 constant-value grammar.
    Const2,
    /// EFF-1 effect-row grammar.
    Eff1,
    /// The redesigned REL-1's contract, invariant and relation grammar.
    Rel1,
}

/// One of the four name predicates used by DIAG-1 name-slot attribution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NamePredicate {
    /// IDENT.
    Identifier,
    /// TYPEID.
    TypeIdentifier,
    /// LABEL.
    Label,
    /// OPNAME.
    OperationName,
}

impl NamePredicate {
    /// Returns the corresponding complete terminal predicate.
    #[must_use]
    pub const fn terminal(self) -> TerminalPredicate {
        match self {
            Self::Identifier => TerminalPredicate::Identifier,
            Self::TypeIdentifier => TerminalPredicate::TypeIdentifier,
            Self::Label => TerminalPredicate::Label,
            Self::OperationName => TerminalPredicate::OperationName,
        }
    }
}

/// One position in an exact two-token predictive word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LookaheadPredicate {
    /// One approved predicate over a formed token.
    Terminal(TerminalPredicate),
    /// The non-token end-of-source sentinel.
    SourceEnd,
}

/// Dense identity of one source-EBNF node of one of the two grammars.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GrammarNodeId(u16);

impl GrammarNodeId {
    pub(crate) const fn new(index: u16) -> Self {
        Self(index)
    }

    /// Returns the dense contract-local index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// The closed runtime form of one source-EBNF node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GrammarNodeKind {
    /// One reference to another normative production.
    Production(Production),
    /// One source terminal occurrence, possibly expanding to two raw tokens.
    TerminalSequence,
    /// An ordered sequence.
    Sequence,
    /// A left-to-right source choice without priority semantics.
    Choice,
    /// A source grouping node.
    Group,
    /// An absent-or-once source node.
    Optional,
    /// A zero-or-more source repetition.
    RepeatZero,
    /// A one-or-more source repetition.
    RepeatOne,
}

/// One immutable source-EBNF node record.
#[derive(Clone, Copy, Debug)]
pub struct GrammarNode {
    kind: GrammarNodeKind,
    range_start: u16,
    range_len: u8,
    decision: Option<u16>,
    atom_only_reference: bool,
}

impl GrammarNode {
    pub(crate) const fn new(
        kind: GrammarNodeKind,
        range_start: u16,
        range_len: u8,
        decision: Option<u16>,
        atom_only_reference: bool,
    ) -> Self {
        Self {
            kind,
            range_start,
            range_len,
            decision,
            atom_only_reference,
        }
    }

    /// Returns this node's closed kind.
    #[must_use]
    pub const fn kind(self) -> GrammarNodeKind {
        self.kind
    }

    /// Returns the child-node slice for a structural node.
    #[must_use]
    pub fn children(self) -> &'static [GrammarNodeId] {
        if !matches!(
            self.kind,
            GrammarNodeKind::Sequence
                | GrammarNodeKind::Choice
                | GrammarNodeKind::Group
                | GrammarNodeKind::Optional
                | GrammarNodeKind::RepeatZero
                | GrammarNodeKind::RepeatOne
        ) {
            return &[];
        }
        let start = self.range_start as usize;
        &generated::GRAMMAR_CHILDREN[start..start + self.range_len as usize]
    }

    /// Returns the terminal sequence for a terminal-bearing node.
    #[must_use]
    pub fn terminals(self) -> &'static [LookaheadPredicate] {
        if self.kind != GrammarNodeKind::TerminalSequence {
            return &[];
        }
        let start = self.range_start as usize;
        &generated::GRAMMAR_TERMINALS[start..start + self.range_len as usize]
    }

    /// Returns this node's predictive decision, if it owns one.
    #[must_use]
    pub fn decision(self) -> Option<&'static Decision> {
        self.decision
            .map(|index| &generated::DECISIONS[index as usize])
    }

    /// Whether this reference enters an atom-only GRAM-9 position.
    #[must_use]
    pub const fn is_atom_only_reference(self) -> bool {
        self.atom_only_reference
    }
}

/// One source-EBNF decision kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecisionKind {
    /// A written `|` choice.
    Choice,
    /// A written `?` decision.
    Optional,
    /// A written `*` continuation decision.
    Repeat0,
    /// A written `+` continuation decision.
    Repeat1,
}

/// Closed DIAG-1 behavior attached to a predictive frontier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecisionContext {
    /// No construct-entry or program-leftover override.
    Ordinary,
    /// An `item`, `stmt`, or contract-clause frontier.
    ConstructEntry,
    /// The per-source `program` item repetition.
    ProgramItems,
}

/// One exact strong-LL(2) decision and its contiguous row range.
#[derive(Clone, Copy, Debug)]
pub struct Decision {
    node: GrammarNodeId,
    production: Production,
    kind: DecisionKind,
    context: DecisionContext,
    arm_count: u8,
    row_start: u16,
    row_len: u16,
    first_index: u16,
}

impl Decision {
    pub(crate) const fn new(
        node: GrammarNodeId,
        production: Production,
        kind: DecisionKind,
        context: DecisionContext,
        arm_count: u8,
        rows: [u16; 2],
        first_index: u16,
    ) -> Self {
        Self {
            node,
            production,
            kind,
            context,
            arm_count,
            row_start: rows[0],
            row_len: rows[1],
            first_index,
        }
    }

    /// Returns the stable source-EBNF node identity.
    #[must_use]
    pub const fn node(self) -> GrammarNodeId {
        self.node
    }

    /// Returns the containing production.
    #[must_use]
    pub const fn production(self) -> Production {
        self.production
    }

    /// Returns the source decision kind.
    #[must_use]
    pub const fn kind(self) -> DecisionKind {
        self.kind
    }

    /// Returns closed diagnostic-entry metadata.
    #[must_use]
    pub const fn context(self) -> DecisionContext {
        self.context
    }

    /// Returns the number of source arms.
    #[must_use]
    pub const fn arm_count(self) -> u8 {
        self.arm_count
    }

    /// Returns every provenance-retaining SELECT2 row in source-arm order.
    #[must_use]
    pub fn rows(self) -> &'static [SelectRow] {
        let start = self.row_start as usize;
        &generated::SELECT_ROWS[start..start + self.row_len as usize]
    }

    /// The original rows whose first predicate is exactly `predicate`.
    /// Buckets preserve source-row order; the diagnostic frontier still reads
    /// the full row sequence. A token's complete membership selects every
    /// applicable bucket, including the `unit`/`literal` overlap.
    pub(crate) fn rows_starting_with(
        self,
        predicate: LookaheadPredicate,
    ) -> impl Iterator<Item = &'static SelectRow> {
        let index = match predicate {
            LookaheadPredicate::Terminal(terminal) => usize::from(terminal.index()),
            LookaheadPredicate::SourceEnd => ALL_TERMINAL_PREDICATES.len(),
        };
        let [start, len] = generated::SELECT_FIRST_INDEX[usize::from(self.first_index)][index];
        generated::SELECT_FIRST_ROWS[usize::from(start)..usize::from(start) + usize::from(len)]
            .iter()
            .map(|row| &generated::SELECT_ROWS[usize::from(*row)])
    }
}

/// One SELECT-row position with source-EBNF diagnostic provenance.
#[derive(Clone, Copy, Debug)]
pub struct SelectAtom {
    predicate: LookaheadPredicate,
    provenance: Option<GrammarNodeId>,
    inside_arm: bool,
    transparent_name: Option<NamePredicate>,
    atom_only: bool,
}

impl SelectAtom {
    pub(crate) const fn new(
        predicate: LookaheadPredicate,
        provenance: Option<GrammarNodeId>,
        inside_arm: bool,
        transparent_name: Option<NamePredicate>,
        atom_only: bool,
    ) -> Self {
        Self {
            predicate,
            provenance,
            inside_arm,
            transparent_name,
            atom_only,
        }
    }

    /// Returns the terminal predicate or source-end sentinel.
    #[must_use]
    pub const fn predicate(self) -> LookaheadPredicate {
        self.predicate
    }

    /// Returns the unique source-EBNF terminal occurrence, when one exists.
    #[must_use]
    pub const fn provenance(self) -> Option<GrammarNodeId> {
        self.provenance
    }

    /// Whether this position came from inside the selected source arm.
    #[must_use]
    pub const fn is_inside_arm(self) -> bool {
        self.inside_arm
    }

    /// Returns a transparent mandatory-name endpoint, when one exists.
    #[must_use]
    pub const fn transparent_name(self) -> Option<NamePredicate> {
        self.transparent_name
    }

    /// Whether this predicate is reached through a GRAM-9 atom-only occurrence.
    #[must_use]
    pub const fn is_atom_only(self) -> bool {
        self.atom_only
    }
}

/// One provenance-retaining row for one source arm.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectRow {
    arm: u8,
    first: u16,
    second: u16,
}

impl SelectRow {
    pub(crate) const fn new(arm: u8, first: u16, second: u16) -> Self {
        Self { arm, first, second }
    }

    /// Returns the source arm index.
    #[must_use]
    pub const fn arm(self) -> u8 {
        self.arm
    }

    /// Returns the requested position, zero or one.
    #[must_use]
    pub fn position(self, index: usize) -> Option<SelectAtom> {
        let atom = match index {
            0 => self.first,
            1 => self.second,
            _ => return None,
        };
        select_atom(atom)
    }
}

impl Production {
    /// Returns the root source-EBNF node for this production in the grammar
    /// `rules` read, when that grammar has the production.
    #[must_use]
    pub fn root(self, rules: RuleSet) -> Option<GrammarNodeId> {
        tables(rules).roots[self.index()]
    }

    /// Returns the numbered rule containing this production in the grammar
    /// `rules` read, when that grammar has the production.
    #[must_use]
    pub fn owner(self, rules: RuleSet) -> Option<RuleOwner> {
        tables(rules).owners[self.index()]
    }

    /// Reports whether this production is a grammar start: `program` for
    /// interface and implementation sources, `graph_file` for the module graph,
    /// or `graph_segment` for intermediate diagnostics [DIAG-1]. A start
    /// production is the derivation root and never a child.
    #[must_use]
    pub const fn is_start(self) -> bool {
        matches!(self, Self::Program | Self::GraphFile | Self::GraphSegment)
    }
}

/// Returns every production of the grammar `rules` read, in
/// specification-definition order.
#[must_use]
pub fn productions(rules: RuleSet) -> &'static [Production] {
    tables(rules).productions
}

/// Returns one checked grammar node.
#[must_use]
pub fn grammar_node(node: GrammarNodeId) -> Option<GrammarNode> {
    generated::GRAMMAR_NODES.get(node.index()).copied()
}

/// Unpadded FIRST(2) words of a node, or its zero-or-more repetition tail.
/// Diagnostic callers concatenate these with their own pending tasks.
pub(crate) fn grammar_prefixes(
    node: GrammarNodeId,
    repeat_tail: bool,
) -> impl Iterator<Item = [Option<SelectAtom>; 2]> {
    let ranges = if repeat_tail {
        &generated::TAIL_PREFIX_RANGES
    } else {
        &generated::NODE_PREFIX_RANGES
    };
    let [start, len] = ranges[node.index()];
    generated::GRAMMAR_PREFIXES[start..start + len]
        .iter()
        .map(|[first, second]| [select_atom(*first), select_atom(*second)])
}

/// The atom at a table position, or none past the table's end.
fn select_atom(index: u16) -> Option<SelectAtom> {
    generated::SELECT_ATOMS.get(usize::from(index)).copied()
}

/// Returns all terminal predicates of the grammar `rules` read, in first
/// source-grammar occurrence order.
#[must_use]
pub fn diagnostic_terminal_order(rules: RuleSet) -> &'static [LookaheadPredicate] {
    tables(rules).diagnostic_order
}

/// The child sequence of one [PRE-1] declaration head: `fn_sig`'s generated
/// sequence with `fn_decl`'s generated `generics?` node spliced in after the
/// leading `"fn" IDENT`, exactly as [PRE-1] defines the record.
///
/// The record has no source body, and its semicolon is table punctuation.
/// Reusing these generated nodes introduces no grammar datum or source item
/// production. Only the prelude reader uses this sequence; an interface
/// member's ordinary `fn_sig` still admits no generic header.
pub(crate) fn prelude_signature_children(rules: RuleSet) -> Option<Vec<GrammarNodeId>> {
    let signature = grammar_node(Production::FnSig.root(rules)?)?;
    if !matches!(signature.kind(), GrammarNodeKind::Sequence) {
        return None;
    }
    let [name, identifier, rest @ ..] = signature.children() else {
        return None;
    };
    if !is_terminal(*name, TerminalPredicate::Fixed(FixedTerminal::Fn))
        || !is_terminal(*identifier, TerminalPredicate::Identifier)
    {
        return None;
    }
    let header = optional_generics_node(rules)?;
    let mut children = vec![*name, *identifier, header];
    children.extend_from_slice(rest);
    Some(children)
}

/// Whether this node is exactly the one generated occurrence of `predicate`.
fn is_terminal(node: GrammarNodeId, predicate: TerminalPredicate) -> bool {
    grammar_node(node).is_some_and(|node| {
        matches!(node.kind(), GrammarNodeKind::TerminalSequence)
            && node.terminals() == [LookaheadPredicate::Terminal(predicate)]
    })
}

/// `fn_decl`'s own `generics?` node, found in the generated tables rather
/// than written down, so a grammar amendment moves it without editing this.
fn optional_generics_node(rules: RuleSet) -> Option<GrammarNodeId> {
    grammar_node(Production::FnDecl.root(rules)?)?
        .children()
        .iter()
        .copied()
        .find(|child| {
            grammar_node(*child).is_some_and(|node| {
                matches!(node.kind(), GrammarNodeKind::Optional)
                    && node
                        .children()
                        .first()
                        .and_then(|inner| grammar_node(*inner))
                        .is_some_and(|inner| {
                            matches!(
                                inner.kind(),
                                GrammarNodeKind::Production(Production::Generics)
                            )
                        })
            })
        })
}

#[cfg(test)]
mod tests;
