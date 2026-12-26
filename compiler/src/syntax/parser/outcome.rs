use core::fmt;

use crate::syntax::grammar::{
    LookaheadPredicate, Production, RuleOwner, diagnostic_terminal_order,
};
use crate::syntax::terminal::TerminalSet;
use crate::{ByteOffset, RuleSet, SourceId};

use crate::ClassifiedBundle;

use super::DerivationTree;

/// Which explicit parser ceiling was exceeded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseLimit {
    /// Total deterministic parser and diagnostic work units.
    Work,
    /// Simultaneously pending iterative parser tasks.
    Tasks,
    /// Simultaneously open production frames.
    Frames,
    /// Terminal leaves plus production nodes in the private postorder arena.
    Elements,
}

/// Caller-selected implementation ceilings for active-specification parsing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ParseLimits {
    /// Maximum parser and diagnostic work units.
    pub max_work: u64,
    /// Maximum pending task-stack length.
    pub max_tasks: u64,
    /// Maximum open production-frame depth.
    pub max_frames: u64,
    /// Maximum private postorder element count.
    pub max_elements: u64,
}

/// Which parser allocation could not be extended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseStorage {
    /// Iterative parser or diagnostic tasks.
    Tasks,
    /// Open production frames.
    Frames,
    /// Private postorder derivation elements.
    Elements,
}

/// A toolchain resource failure, never a Whitefoot source verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseResourceFailure {
    /// A configured inclusive ceiling was exceeded.
    LimitExceeded {
        /// Exceeded ceiling category.
        limit: ParseLimit,
        /// Configured inclusive maximum.
        maximum: u64,
        /// Exact requested value beyond that maximum.
        actual: u64,
    },
    /// A host allocation length could not represent the requested count.
    AddressSpaceExceeded {
        /// Affected storage category.
        storage: ParseStorage,
        /// Requested element count.
        requested: u64,
    },
    /// The allocator could not extend already-counted storage.
    StorageUnavailable {
        /// Affected storage category.
        storage: ParseStorage,
        /// Requested element count.
        requested: u64,
    },
}

/// An invocation-envelope failure, never a Whitefoot source verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseInvocationFailure {
    /// PROG-2 requires one nonempty ordered source sequence.
    EmptySourceBundle,
    /// Classified input and syntax data name different numbered specifications.
    SpecificationMismatch,
}

/// An impossible condition in trusted grammar data or parser control flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseCompilerFailure {
    /// A generated source-EBNF node identity was absent.
    MissingGrammarNode,
    /// A generated node had a kind or range impossible for its task.
    InvalidGrammarData,
    /// More than one source arm accepted the same complete lookahead.
    PredictiveConflict,
    /// A task completed without its required production frame.
    MissingProductionFrame,
    /// A production completed under a different frame kind.
    ProductionFrameMismatch,
    /// A non-program production derived no terminal extent.
    MissingProductionExtent,
    /// One production attempted to span two source records.
    CrossSourceProduction,
    /// A classified source partition contained a token from another source.
    TokenSourceMismatch,
    /// Diagnostic descent reached a successful arm end after recognition failed.
    DiagnosticReachedSuccessfulEnd,
    /// A checked parser counter overflowed.
    CounterOverflow,
}

/// Exact source-byte coordinate for a pre-tree grammar rejection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SyntaxCoordinate {
    source: SourceId,
    start: ByteOffset,
    end: ByteOffset,
}

impl SyntaxCoordinate {
    pub(crate) const fn new(source: SourceId, start: ByteOffset, end: ByteOffset) -> Self {
        Self { source, start, end }
    }

    /// Returns the bundle-order source identity.
    #[must_use]
    pub const fn source(self) -> SourceId {
        self.source
    }

    /// Returns the inclusive byte start.
    #[must_use]
    pub const fn start(self) -> ByteOffset {
        self.start
    }

    /// Returns the exclusive byte end.
    #[must_use]
    pub const fn end(self) -> ByteOffset {
        self.end
    }
}

/// Numbered language rule selected by exact DIAG-1 grammar attribution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyntaxRule {
    /// FORM-1 unknown construct or canonical-form grammar spelling.
    Form1,
    /// FORM-2 exact per-source canonical byte formatting.
    Form2,
    /// FORM-3 name spelling.
    Form3,
    /// FORM-5 numeric-form membership.
    Form5,
    /// GRAM-2 item grammar.
    Gram2,
    /// GRAM-3 type grammar.
    Gram3,
    /// GRAM-4 statement grammar.
    Gram4,
    /// GRAM-5 expression grammar.
    Gram5,
    /// GRAM-9 atom-only flat-computation rule.
    Gram9,
    /// CONST-1 constant-expression grammar.
    Const1,
    /// CONST-2 constant-value grammar.
    Const2,
    /// EFF-1 effect-row grammar.
    Eff1,
    /// MOD-5 qualified path written where a value stands.
    Mod5,
    /// The same path under the draft, whose MOD-13 states it.
    Mod13,
    /// The redesigned REL-1's contract, invariant and relation grammar.
    Rel1,
}

impl SyntaxRule {
    /// Returns the exact numbered rule spelling from the active kernel specification.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::Form1 => "FORM-1",
            Self::Form2 => "FORM-2",
            Self::Form3 => "FORM-3",
            Self::Form5 => "FORM-5",
            Self::Gram2 => "GRAM-2",
            Self::Gram3 => "GRAM-3",
            Self::Gram4 => "GRAM-4",
            Self::Gram5 => "GRAM-5",
            Self::Gram9 => "GRAM-9",
            Self::Const1 => "CONST-1",
            Self::Const2 => "CONST-2",
            Self::Eff1 => "EFF-1",
            Self::Mod5 => "MOD-5",
            Self::Mod13 => "MOD-13",
            Self::Rel1 => "REL-1",
        }
    }
}

impl From<RuleOwner> for SyntaxRule {
    fn from(owner: RuleOwner) -> Self {
        match owner {
            RuleOwner::Gram2 => Self::Gram2,
            RuleOwner::Gram3 => Self::Gram3,
            RuleOwner::Gram4 => Self::Gram4,
            RuleOwner::Gram5 => Self::Gram5,
            RuleOwner::Const1 => Self::Const1,
            RuleOwner::Const2 => Self::Const2,
            RuleOwner::Eff1 => Self::Eff1,
            RuleOwner::Rel1 => Self::Rel1,
        }
    }
}

/// Closed expected-terminal set in the first-occurrence order of the grammar
/// it was read from.
#[derive(Clone, Copy)]
pub struct ExpectedTerminals {
    rules: RuleSet,
    terminals: TerminalSet,
    source_end: bool,
}

/// The set as the spellings a writer would have to write here.
///
/// The membership set is a bitfield, and printing the bitfield told a writer
/// nothing they could act on: the number `38424498140022966840644862354` is
/// the same fact as `["(", "IDENT", "literal", …]` and only one of the two can
/// be read. The order is DIAG-1's, so it is the grammar's order and not the
/// storage order.
impl fmt::Debug for ExpectedTerminals {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_list()
            .entries(self.iter().map(|predicate| match predicate {
                LookaheadPredicate::Terminal(terminal) => terminal.spelling(),
                LookaheadPredicate::SourceEnd => "end of source",
            }))
            .finish()
    }
}

impl ExpectedTerminals {
    /// Returns whether the set contains one terminal or the end sentinel.
    #[must_use]
    pub const fn contains(self, predicate: LookaheadPredicate) -> bool {
        match predicate {
            LookaheadPredicate::Terminal(terminal) => self.terminals.contains(terminal),
            LookaheadPredicate::SourceEnd => self.source_end,
        }
    }

    /// Returns the distinct expected predicates in exact DIAG-1 order.
    pub fn iter(self) -> impl Iterator<Item = LookaheadPredicate> {
        diagnostic_terminal_order(self.rules)
            .iter()
            .copied()
            .filter(move |predicate| self.contains(*predicate))
            .chain(self.source_end.then_some(LookaheadPredicate::SourceEnd))
    }

    /// Returns the number of distinct expected predicates.
    #[must_use]
    pub fn len(self) -> usize {
        self.iter().count()
    }

    /// Returns whether no terminal or end sentinel is present.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.terminals.is_empty() && !self.source_end
    }
}

pub(crate) struct ExpectedBuilder {
    rules: RuleSet,
    terminals: TerminalSet,
    source_end: bool,
}

impl ExpectedBuilder {
    pub(crate) const fn empty(rules: RuleSet) -> Self {
        Self {
            rules,
            terminals: TerminalSet::empty(),
            source_end: false,
        }
    }

    pub(crate) const fn only_end(rules: RuleSet) -> Self {
        Self {
            rules,
            terminals: TerminalSet::empty(),
            source_end: true,
        }
    }

    pub(crate) fn insert(&mut self, predicate: LookaheadPredicate) {
        match predicate {
            LookaheadPredicate::Terminal(terminal) => self.terminals.insert(terminal),
            LookaheadPredicate::SourceEnd => self.source_end = true,
        }
    }

    pub(crate) const fn finish(self) -> ExpectedTerminals {
        ExpectedTerminals {
            rules: self.rules,
            terminals: self.terminals,
            source_end: self.source_end,
        }
    }
}

/// The repair a grammar rejection carries [DIAG-1].
///
/// Most repairs are fixed by the grammar position alone. A qualified path
/// written where a value stands is repaired by the alias that binds its final
/// name [MOD-4, MOD-5], and a name written with a fixed grammar word is
/// repaired by renaming it [FORM-3], so those repairs name what the source
/// wrote and their words are formed from the source bytes when the rejection
/// is rendered.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyntaxRepair {
    /// A sentence the grammar position fixes on its own.
    Fixed(&'static str),
    /// The alias that binds a qualified path's final name.
    QualifiedValue(QualifiedValuePath),
    /// The rename that frees a name written with a fixed grammar word: the
    /// coordinate of that word, whose sentence says what in the grammar
    /// takes it and suggests a spelling the source does not write.
    ReservedName(SyntaxCoordinate),
}

impl SyntaxRepair {
    /// The repair's words for a unit formed under `rules`, reading any
    /// spelling it names from the bytes of the source the rejection cites.
    #[must_use]
    pub fn sentence(self, rules: RuleSet, source: &[u8]) -> Option<String> {
        match self {
            Self::Fixed(sentence) => Some(sentence.to_owned()),
            Self::QualifiedValue(path) => path.sentence(source),
            Self::ReservedName(name) => {
                let start = usize::try_from(name.start().value()).ok()?;
                let end = usize::try_from(name.end().value()).ok()?;
                let spelling = core::str::from_utf8(source.get(start..end)?).ok()?;
                crate::diagnostic_repairs::reserved_name_fix(rules, spelling, |candidate| {
                    crate::diagnostic_repairs::source_word(source, candidate)
                })
            }
        }
    }

    /// The source whose bytes the repair's words read.
    #[must_use]
    pub const fn source(self) -> Option<SourceId> {
        match self {
            Self::Fixed(_) => None,
            Self::QualifiedValue(path) => Some(path.source),
            Self::ReservedName(name) => Some(name.source()),
        }
    }
}

/// A qualified path `("pkg" | "std" | IDENT) "::" IDENT ("::" IDENT)*` that
/// no call's `(` or `::` follows [MOD-5].
///
/// It keeps the two tokens its repair names, its root and its final IDENT,
/// and the path is the interval from the one to the other; four offsets
/// rather than three coordinates keep a grammar rejection small.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QualifiedValuePath {
    source: SourceId,
    root_start: ByteOffset,
    root_end: ByteOffset,
    name_start: ByteOffset,
    name_end: ByteOffset,
}

impl QualifiedValuePath {
    pub(crate) const fn new(root: SyntaxCoordinate, name: SyntaxCoordinate) -> Self {
        Self {
            source: root.source,
            root_start: root.start,
            root_end: root.end,
            name_start: name.start,
            name_end: name.end,
        }
    }

    /// The complete path, from its root through its final IDENT.
    #[must_use]
    pub const fn path(self) -> SyntaxCoordinate {
        SyntaxCoordinate::new(self.source, self.root_start, self.name_end)
    }

    /// The root: `pkg`, `std` or an IDENT.
    #[must_use]
    pub const fn root(self) -> SyntaxCoordinate {
        SyntaxCoordinate::new(self.source, self.root_start, self.root_end)
    }

    /// The final IDENT, the name the repair's alias binds.
    #[must_use]
    pub const fn name(self) -> SyntaxCoordinate {
        SyntaxCoordinate::new(self.source, self.name_start, self.name_end)
    }

    fn sentence(self, source: &[u8]) -> Option<String> {
        let text = |coordinate: SyntaxCoordinate| {
            let start = usize::try_from(coordinate.start().value()).ok()?;
            let end = usize::try_from(coordinate.end().value()).ok()?;
            core::str::from_utf8(source.get(start..end)?).ok()
        };
        Some(super::diagnostic::qualified_value_fix(
            text(self.path())?,
            text(self.root())?,
            text(self.name())?,
        ))
    }
}

/// The first exact grammar-derivation rejection in stage order.
#[derive(Clone, Copy)]
pub struct SyntaxIssue {
    pub(crate) rule: SyntaxRule,
    pub(crate) coordinate: SyntaxCoordinate,
    pub(crate) expected: ExpectedTerminals,
    pub(crate) mechanical_fix: Option<SyntaxRepair>,
}

/// The expectation list, plus the repair when the owning rule has one.
///
/// A rule that admits exactly one restructuring can name it; a rule whose
/// repair is "write one of these terminals instead" already said everything it
/// knows in `expected`. Printing `mechanical_fix: None` on the second kind
/// would be noise, so the field appears only when it carries a sentence.
impl fmt::Debug for SyntaxIssue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut record = formatter.debug_struct("SyntaxIssue");
        record
            .field("rule", &self.rule)
            .field("coordinate", &self.coordinate)
            .field("expected", &self.expected);
        match self.mechanical_fix {
            Some(SyntaxRepair::Fixed(sentence)) => {
                record.field("mechanical_fix", &sentence);
            }
            Some(SyntaxRepair::QualifiedValue(path)) => {
                record.field("mechanical_fix", &path);
            }
            Some(SyntaxRepair::ReservedName(name)) => {
                record.field("mechanical_fix", &name);
            }
            None => {}
        }
        record.finish()
    }
}

impl SyntaxIssue {
    /// Returns the one numbered language rule selected by DIAG-1.
    #[must_use]
    pub const fn rule(self) -> SyntaxRule {
        self.rule
    }

    /// Returns the exact source-byte failure coordinate.
    #[must_use]
    pub const fn coordinate(self) -> SyntaxCoordinate {
        self.coordinate
    }

    /// Returns the complete expected-terminal set.
    #[must_use]
    pub const fn expected(self) -> ExpectedTerminals {
        self.expected
    }

    /// Returns the repair the rejection carries, when its rule has one.
    #[must_use]
    pub const fn mechanical_fix(self) -> Option<SyntaxRepair> {
        self.mechanical_fix
    }
}

/// Complete private grammar derivation over one classified bundle.
///
/// This value is not a finalized tree, `CanonicalSyntaxUnit`, portable syntax
/// identity, semantic verdict, or compilation acceptance capability.
#[derive(Debug)]
pub struct ParsedBundle {
    pub(crate) classified: ClassifiedBundle,
    pub(crate) tree: DerivationTree,
}

impl ParsedBundle {
    /// Returns the exact classified source input retained by the derivation.
    #[must_use]
    pub const fn classified_bundle(&self) -> &ClassifiedBundle {
        &self.classified
    }

    /// Returns the complete matched terminal-leaf count.
    #[must_use]
    pub const fn terminal_count(&self) -> u64 {
        self.tree.terminal_count
    }

    /// Returns the complete production-node count, including one program root.
    #[must_use]
    pub const fn production_count(&self) -> u64 {
        self.tree.production_count
    }

    /// Returns the private postorder element count.
    #[must_use]
    pub fn element_count(&self) -> usize {
        self.tree.elements.len()
    }

    /// Returns the root's number of flattened top-level item children.
    #[must_use]
    pub fn top_level_item_count(&self) -> Option<u32> {
        match self.tree.elements.last()? {
            super::DerivationElement::Production {
                production: Production::Program,
                child_count,
                ..
            } => Some(*child_count),
            _ => None,
        }
    }

    /// Returns the complete root children's token extents in reverse source
    /// order. Skipping each child's postorder subtree visits only top-level
    /// items or graph rows, without finalizing or copying the derivation.
    pub(crate) fn top_level_extents(&self) -> impl Iterator<Item = SyntaxCoordinate> + '_ {
        let mut end = self.tree.elements.len().saturating_sub(1);
        core::iter::from_fn(move || {
            let super::DerivationElement::Production {
                subtree_elements,
                extent:
                    super::tree::DerivationExtent::Source {
                        source,
                        start,
                        end: stop,
                    },
                ..
            } = self.tree.elements.get(end.checked_sub(1)?)?
            else {
                return None;
            };
            end = end.checked_sub(usize::try_from(*subtree_elements).ok()?)?;
            Some(SyntaxCoordinate::new(*source, *start, *stop))
        })
    }
}

/// Failure-atomic result of complete active-specification grammar derivation.
#[derive(Debug)]
pub enum ParseOutcome {
    /// Every source derived completely into one private postorder program tree.
    Complete(ParsedBundle),
    /// The first grammar defect under exact DIAG-1 stage order.
    SourceIssue(SyntaxIssue),
    /// Explicit ceilings or host storage prevented completion or diagnosis.
    ResourceFailure(ParseResourceFailure),
    /// The bound invocation envelope does not select this parser contract.
    InvocationFailure(ParseInvocationFailure),
    /// A trusted grammar-data or parser invariant failed.
    CompilerFailure(ParseCompilerFailure),
}

pub(crate) struct Work {
    used: u64,
    maximum: u64,
}

impl Work {
    pub(crate) const fn new(maximum: u64) -> Self {
        Self { used: 0, maximum }
    }

    pub(crate) fn spend(&mut self, amount: u64) -> Result<(), ParseResourceFailure> {
        let actual = self
            .used
            .checked_add(amount)
            .ok_or(ParseResourceFailure::LimitExceeded {
                limit: ParseLimit::Work,
                maximum: self.maximum,
                actual: u64::MAX,
            })?;
        if actual > self.maximum {
            return Err(ParseResourceFailure::LimitExceeded {
                limit: ParseLimit::Work,
                maximum: self.maximum,
                actual,
            });
        }
        self.used = actual;
        Ok(())
    }
}
