//! [MOD-8] the keys and spellings of proof receipts: what an accepted check
//! of one function concluded, kept for a later check that would judge the
//! same checked function against the same boundaries.
//!
//! The key of a receipt is the canonical text of exactly what the judgment
//! reads: the function's derived `Debug` rendering and the rendering of every
//! entity it names, closed under naming. Program-wide dense identities are
//! spelled by stable identity (a symbol, the key resolution minted for a
//! declaration or an item, a stable type spelling, a node's key relative to
//! its item), and declarations local to a function are numbered by first
//! appearance. An identity with no name of its own (an interned proof path)
//! is numbered by first appearance too and expanded where first named to what
//! it stands for. So adding an unrelated declaration, reordering items,
//! moving a record or interning other places first renames nothing a key
//! reads. A rendering that names an identity no spelling covers yields no
//! key, and the function is judged as if no receipt existed.
//!
//! A rejection is never recorded, so a failing function is judged afresh and
//! reported where its current source stands. What each record holds is told
//! where it is made ([`draft`]).

mod draft;
mod permissions;

pub(super) use draft::{DraftReceipts, PermissionRecords, Reach};
pub(super) use permissions::KeptPermissions;

use crate::semantic::RelationPlace;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::{HashMap, HashSet};

use super::behavior::contracts::FORMED_APART;
use super::{CheckStop, Checker};
use crate::semantic::model::{CheckedConstant, CheckedFunction, CheckedType, IntegerType, NominalId};
use crate::semantic::place_graph::PlaceId;
use crate::semantic::places::{CapturedPlaceId, FormalOffsetId};
use crate::{DeclarationId, DeclarationRole, NodePath};

/// A node as a receipt names it: its item's stable spelling and its path
/// below that item.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ReceiptNodePath {
    item: String,
    components: Vec<u32>,
}

/// The identifier kinds a checked value's rendering can carry, by the
/// newtype names their derived `Debug` prints.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum IdKind {
    Function,
    Nominal,
    Declaration,
    Constant,
    Element,
    DerivedConst,
    Module,
    FunctionReference,
    Node,
    Source,
    Scope,
    Offset,
    CapturedPlace,
    FormalOffset,
    /// A node of the graph of places references name.
    Place,
    /// A formal's contract at one actual, which only the draft's rules keep.
    FormalContract,
}

impl IdKind {
    /// The kind a newtype name denotes, when it is a program-wide identity.
    fn program_wide(name: &str) -> Option<Self> {
        Some(match name {
            "FunctionId" => Self::Function,
            "NominalId" => Self::Nominal,
            "DeclarationId" => Self::Declaration,
            "CheckedConstantId" => Self::Constant,
            "CheckedElement" => Self::Element,
            "DerivedConstId" => Self::DerivedConst,
            "ModuleId" => Self::Module,
            "FunctionReferenceId" => Self::FunctionReference,
            "NodeId" => Self::Node,
            "SourceId" => Self::Source,
            "ScopeId" => Self::Scope,
            "ByteOffset" => Self::Offset,
            "CapturedPlaceId" => Self::CapturedPlace,
            "FormalOffsetId" => Self::FormalOffset,
            "PlaceId" => Self::Place,
            "FormalContractId" => Self::FormalContract,
            _ => return None,
        })
    }
}

/// Newtypes whose values are local to one function's analysis or fixed by
/// the compiler itself, so their dense value is already stable.
fn stable_by_construction(name: &str) -> bool {
    matches!(
        name,
        "BindingId"
            | "CheckedLoopId"
            | "TermId"
            | "GoalId"
            | "DerivationId"
            | "FlowEventId"
            | "AffineTermId"
            | "BuiltinPreludeId"
            | "ContainerNominalId"
            | "OperationFamilyId"
            | "PreludeDeclarationId"
            | "GrammarNodeId"
    )
}

/// How one program-wide identity is spelled in a key.
pub(super) enum Spelling {
    /// By a stable identity.
    Stable(String),
    /// A declaration local to a function: numbered by first appearance in
    /// the key.
    Local,
    /// Numbered by first appearance like a local, and expanded where first
    /// named, like a stable identity: an identity with no name of its own.
    Numbered,
}

/// The canonical text of one receipt key under construction.
#[derive(Default)]
pub(super) struct StableText {
    text: String,
    locals: HashMap<(IdKind, u64), usize>,
    named: Vec<(IdKind, u64)>,
    seen: HashSet<(IdKind, u64)>,
    /// The spelling each named identity took, and the identities that took
    /// each spelling, so two identities one spelling covers stay apart.
    spelled: HashMap<(IdKind, u64), String>,
    spellers: HashMap<String, Vec<(IdKind, u64)>>,
}

impl StableText {
    /// Appends a section label, which keeps the renderings of different
    /// entities apart.
    pub(super) fn label(&mut self, label: &str) {
        self.text.push('\n');
        self.text.push_str(label);
        self.text.push('\n');
    }

    /// Appends one derived `Debug` rendering with every program-wide
    /// identity respelled: `spell` spells a dense identity, and `item` spells
    /// the top-level item a node path's first component selects. Returns
    /// `None`, leaving the text unusable, when the rendering names an
    /// identity neither can spell.
    pub(super) fn push(
        &mut self,
        rendering: &str,
        spell: &mut dyn FnMut(IdKind, u64) -> Option<Spelling>,
        item: &mut dyn FnMut(u32) -> Option<String>,
    ) -> Option<()> {
        let bytes = rendering.as_bytes();
        let mut index = 0;
        while index < bytes.len() {
            let byte = bytes[index];
            if byte == b'"' {
                // A string literal is data: copied as written, escapes and all.
                let start = index;
                index += 1;
                while index < bytes.len() {
                    match bytes[index] {
                        b'\\' => index += 2,
                        b'"' => {
                            index += 1;
                            break;
                        }
                        _ => index += 1,
                    }
                }
                let end = index.min(bytes.len());
                self.text.push_str(rendering.get(start..end)?);
                continue;
            }
            if byte.is_ascii_alphabetic() || byte == b'_' {
                let start = index;
                while index < bytes.len()
                    && (bytes[index].is_ascii_alphanumeric() || bytes[index] == b'_')
                {
                    index += 1;
                }
                let word = rendering.get(start..index)?;
                // A source coordinate locates a diagnostic and decides
                // nothing an accepted analysis concludes; its byte offsets
                // move with every edit earlier in its file.
                if word == "SyntaxCoordinate"
                    && let Some(end) = coordinate(bytes, index)
                {
                    self.text.push_str("SyntaxCoordinate");
                    index = end;
                    continue;
                }
                if word == "NodePath"
                    && let Some((components, end)) = node_path(bytes, index)
                {
                    self.text.push_str("NodePath(");
                    if let Some((first, rest)) = components.split_first() {
                        self.text.push_str(&item(*first)?);
                        for component in rest {
                            self.text.push('/');
                            self.text.push_str(&component.to_string());
                        }
                    } else {
                        self.text.push_str("root");
                    }
                    self.text.push(')');
                    index = end;
                    continue;
                }
                if let Some((value, end)) = parenthesized_number(bytes, index) {
                    // `CaptureId::Source` and `CaptureId::PageExtent` carry
                    // the node id of a source occurrence; no other checked
                    // value writes a bare number after either word.
                    let kind = if word == "Source" || word == "PageExtent" {
                        Some(IdKind::Node)
                    } else {
                        IdKind::program_wide(word)
                    };
                    if let Some(kind) = kind {
                        self.text.push_str(word);
                        self.text.push('(');
                        match spell(kind, value)? {
                            Spelling::Stable(spelling) => {
                                let spelling = self.distinct(kind, value, spelling);
                                self.text.push_str(&spelling);
                                if self.seen.insert((kind, value)) {
                                    self.named.push((kind, value));
                                }
                            }
                            Spelling::Local => {
                                let next = self.locals.len();
                                let ordinal = *self.locals.entry((kind, value)).or_insert(next);
                                self.text.push_str("local ");
                                self.text.push_str(&ordinal.to_string());
                            }
                            Spelling::Numbered => {
                                let next = self.locals.len();
                                let ordinal = *self.locals.entry((kind, value)).or_insert(next);
                                self.text.push_str("numbered ");
                                self.text.push_str(&ordinal.to_string());
                                if self.seen.insert((kind, value)) {
                                    self.named.push((kind, value));
                                }
                            }
                        }
                        self.text.push(')');
                        index = end;
                        continue;
                    }
                    // A dense identity this key has no spelling for: refuse
                    // rather than read an order-dependent number as identity.
                    if !stable_by_construction(word) && word.ends_with("Id") {
                        return None;
                    }
                }
                self.text.push_str(word);
                continue;
            }
            let character = rendering.get(index..)?.chars().next()?;
            self.text.push(character);
            index += character.len_utf8();
        }
        Some(())
    }

    /// The spelling of one identity in this key: its stable spelling, with
    /// the order of first appearance among the identities that share it
    /// appended when another took it first, so the key keeps which
    /// occurrence names which identity even where a stable spelling leaves
    /// out a distinction, such as a `Box` type's region.
    fn distinct(&mut self, kind: IdKind, value: u64, spelling: String) -> String {
        if let Some(spelled) = self.spelled.get(&(kind, value)) {
            return spelled.clone();
        }
        let sharers = self.spellers.entry(spelling.clone()).or_default();
        let distinct = if sharers.is_empty() {
            spelling
        } else {
            format!("{spelling}#{}", sharers.len())
        };
        sharers.push((kind, value));
        self.spelled.insert((kind, value), distinct.clone());
        distinct
    }

    /// The program-wide identities named so far, in first-appearance order,
    /// from `from` on.
    pub(super) fn named_since(&self, from: usize) -> &[(IdKind, u64)] {
        self.named.get(from..).unwrap_or_default()
    }

    /// The local declarations the key numbered, with their ordinals.
    pub(super) fn local_declarations(&self) -> Vec<(u64, usize)> {
        self.locals
            .iter()
            .filter(|((kind, _), _)| *kind == IdKind::Declaration)
            .map(|((_, value), ordinal)| (*value, *ordinal))
            .collect()
    }

    /// Appends the written integer type of each const parameter the key names
    /// [MSR-6], which the analysis reads beside the parameter itself.
    fn const_parameters(&mut self, types: &HashMap<DeclarationId, IntegerType>) {
        let mut parameters = self
            .local_declarations()
            .into_iter()
            .filter_map(|(declaration, ordinal)| {
                let declaration = DeclarationId::from_index(usize::try_from(declaration).ok()?)?;
                types.get(&declaration).map(|ty| (ordinal, *ty))
            })
            .collect::<Vec<_>>();
        parameters.sort_by_key(|(ordinal, _)| *ordinal);
        self.label("const parameters");
        self.text.push_str(&format!("{parameters:?}"));
    }

    /// The finished key text.
    pub(super) fn into_text(self) -> String {
        self.text
    }
}

/// `(digits)` at `index`: the number and the index after the parenthesis.
fn parenthesized_number(bytes: &[u8], index: usize) -> Option<(u64, usize)> {
    let rest = bytes.get(index..)?;
    let rest = rest.strip_prefix(b"(")?;
    let digits = rest.iter().take_while(|byte| byte.is_ascii_digit()).count();
    if digits == 0 || rest.get(digits) != Some(&b')') {
        return None;
    }
    let value = std::str::from_utf8(rest.get(..digits)?)
        .ok()?
        .parse()
        .ok()?;
    Some((value, index + 1 + digits + 1))
}

/// ` { source: SourceId(a), start: ByteOffset(b), end: ByteOffset(c) }` at
/// `index`: the index after the closing brace.
fn coordinate(bytes: &[u8], index: usize) -> Option<usize> {
    let mut at = index;
    for (label, name) in [
        (&b" { source: "[..], &b"SourceId"[..]),
        (&b", start: "[..], &b"ByteOffset"[..]),
        (&b", end: "[..], &b"ByteOffset"[..]),
    ] {
        at += label.len();
        if bytes.get(at - label.len()..at)? != label {
            return None;
        }
        at += name.len();
        if bytes.get(at - name.len()..at)? != name {
            return None;
        }
        let (_, end) = parenthesized_number(bytes, at)?;
        at = end;
    }
    (bytes.get(at..at + 2)? == b" }").then_some(at + 2)
}

/// ` { components: [a, b, c] }` at `index`: the components and the index
/// after the closing brace.
fn node_path(bytes: &[u8], index: usize) -> Option<(Vec<u32>, usize)> {
    let rest = bytes.get(index..)?;
    let prefix = b" { components: [";
    let rest = rest.strip_prefix(prefix.as_slice())?;
    let close = rest.iter().position(|byte| *byte == b']')?;
    let list = std::str::from_utf8(rest.get(..close)?).ok()?;
    let components = if list.trim().is_empty() {
        Vec::new()
    } else {
        list.split(", ")
            .map(|component| component.parse().ok())
            .collect::<Option<Vec<u32>>>()?
    };
    let after = rest.get(close..)?.strip_prefix(b"] }")?;
    Some((components, bytes.len() - after.len()))
}

/// Where a check finds and keeps proof receipts [MOD-8].
///
/// A store returns only what it was given for exactly the same key; the
/// driver's implementation is the build cache, whose records are checked
/// byte for byte against their key.
pub(crate) trait ProofReceipts: Sync {
    /// The receipt recorded for exactly `key`, when one is present.
    fn load(&self, key: &[u8]) -> Option<Vec<u8>>;
    /// Records the receipt of `key`.
    fn store(&self, key: &[u8], receipt: &[u8]);
    /// Notes an analysis no receipt stood for, so it ran afresh: one whose
    /// key had no usable receipt (`keyed`), or one that built no key.
    fn missed(&self, keyed: bool);
}

/// An item's key as a receipt key spells it: a function's interface
/// declaration and its definition are two items of one function, and a key
/// spells them alike, since a check resolves a use of the function to either
/// one and an analysis recorded by one check is read by another.
fn receipt_item(key: &crate::ItemKey) -> crate::ItemKey {
    match key {
        crate::ItemKey::Declared {
            home: crate::ItemHome::Module { package, path, .. },
            role,
            spelling,
        } => crate::ItemKey::Declared {
            home: crate::ItemHome::Module {
                package: package.clone(),
                path: path.clone(),
                record: crate::SourceRole::Implementation,
            },
            role: *role,
            spelling: spelling.clone(),
        },
        other => other.clone(),
    }
}

/// Stable identities of a checked unit's top-level items, by root-child
/// ordinal: as a key spells them ([`receipt_item`]), and as a receipt names
/// the item a node lies in, by the item's own key. The check of a module
/// holds both the interface declaration and the definition of each of its
/// public functions, and a node of one is not a node of the other.
pub(super) struct ItemSpellings {
    key: SpellingTable,
    node: SpellingTable,
}

/// One spelling of each top-level item, by root-child ordinal, and the item
/// each spelling selects.
struct SpellingTable {
    by_ordinal: Vec<Option<String>>,
    by_spelling: HashMap<String, Option<u32>>,
}

impl SpellingTable {
    fn new(by_ordinal: Vec<Option<String>>) -> Self {
        let mut by_spelling = HashMap::new();
        for (ordinal, spelling) in by_ordinal.iter().enumerate() {
            let Some(spelling) = spelling else {
                continue;
            };
            by_spelling
                .entry(spelling.clone())
                .and_modify(|ordinal| *ordinal = None)
                .or_insert_with(|| u32::try_from(ordinal).ok());
        }
        Self {
            by_ordinal,
            by_spelling,
        }
    }

    fn spelling(&self, ordinal: u32) -> Option<String> {
        self.by_ordinal.get(ordinal as usize)?.clone()
    }

    /// A retained item must select exactly one current item. An ambiguous
    /// spelling makes the receipt incomplete for this unit, so recompute.
    fn ordinal(&self, spelling: &str) -> Option<u32> {
        self.by_spelling.get(spelling).copied().flatten()
    }
}

/// The rendering of everything one function's analysis reads of the
/// function itself [ENT-5]. The [EFF-3] allocation bit is left out: the
/// analysis never reads it, and it can differ between a module's own check
/// and a composition that sees an allocating callee's body. The obligation
/// records are left out too: they are formed from the requirement places,
/// body, separations and postconditions rendered here, and a receipt stands
/// for an analysis that discharged every one of them. The draft's key, whose
/// judgment reads them as its goals, adds them.
fn analyzed_rendering(function: &CheckedFunction) -> String {
    let CheckedFunction {
        formal_hypothesis,
        // A symbolic instance taking its canonical instance's outcomes is
        // never analyzed, and no receipt stands for a symbolic analysis.
        summary_source: _,
        prelude_element: _,
        id,
        declaration,
        module,
        name,
        symbol,
        function_actuals,
        region_parameters,
        parameters,
        result_mode,
        result,
        // The nodes only name the obligations a result's type owes.
        result_nodes: _,
        declared_state_writes,
        declared_state_reads,
        requirements,
        requirement_places,
        routed_requirements,
        postconditions,
        moved_clauses,
        range_facts,
        body,
        reference_origins,
        // Each set above is rendered by its own nodes.
        place_sets: _,
        // Empty under the active rules; the draft's key adds it.
        entry_reference_statements: _,
        reference_key_sets,
        body_disposition,
        allocates: _,
        call_separations,
        separations,
        waiting,
        obligations: _,
    } = function;
    format!(
        "{formal_hypothesis:?}\n{id:?}\n{declaration:?}\n{module:?}\n{name:?}\n{symbol:?}\n\
         {function_actuals:?}\n{region_parameters:?}\n{parameters:?}\n{result_mode:?}\n\
         {result:?}\n{declared_state_writes:?}\n{declared_state_reads:?}\n{requirements:?}\n\
         {requirement_places:?}\n{routed_requirements:?}\n\
         {postconditions:?}\n{moved_clauses:?}\n{range_facts:?}\n{body:?}\n{reference_origins:?}\n\
         {reference_key_sets:?}\n\
         {body_disposition:?}\n{call_separations:?}\n{separations:?}\n\
         {waiting:?}"
    )
}

/// The rendering of what a caller's analysis reads of one callee's written
/// boundary [FN-8, FN-9]: its signature, requirements and each
/// postcondition's selector, substitutions and relation, its range
/// requirements and the range facts it gives callers [RANGE-2], and its
/// clauses the active formation stops at, with each stop. The occurrences a
/// postcondition selects in the callee's body are the callee's own proof and
/// no caller reads them, so an edit to the callee's body that keeps its
/// boundary leaves every caller's key unchanged.
fn claims_rendering(function: &CheckedFunction) -> String {
    let postconditions = function
        .postconditions
        .iter()
        .map(|postcondition| {
            (
                &postcondition.selector,
                &postcondition.type_substitutions,
                &postcondition.const_substitutions,
                &postcondition.relation,
            )
        })
        .collect::<Vec<_>>();
    format!(
        "{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}\n{postconditions:?}\n{:?}\n{:?}\n{:?}",
        function.formal_hypothesis,
        function.symbol,
        function.module,
        function.parameters,
        function.result_mode,
        function.result,
        function.declared_state_writes,
        function.declared_state_reads,
        function.requirements,
        function.routed_requirements,
        function.function_actuals,
        function.range_facts.requirements,
        function.range_facts.postconditions,
        // A moved local invariant is the callee's own proof.
        function
            .moved_clauses
            .iter()
            .filter(|clause| clause.place != RelationPlace::LocalInvariant)
            .collect::<Vec<_>>(),
    )
}

impl Checker<'_, '_> {
    /// How a receipt key spells one program-wide identity, or `None` when
    /// no stable spelling covers it.
    fn receipt_spelling(&self, kind: IdKind, value: u64) -> Option<Spelling> {
        let index = usize::try_from(value).ok()?;
        match kind {
            // It names no function: what it was formed from is written beside
            // it, with the formal's contract at the actual.
            IdKind::Function if value == u64::from(FORMED_APART.0) => Some(Spelling::Local),
            IdKind::Function => Some(Spelling::Stable(
                self.types.signatures.get(index)?.symbol.clone(),
            )),
            IdKind::Nominal => {
                let nominal = NominalId(u32::try_from(index).ok()?);
                self.types
                    .receipt_type(CheckedType::Nominal(nominal))
                    .map(Spelling::Stable)
            }
            IdKind::Element => {
                let ty = self.types.elements.get(index).copied()?;
                self.types
                    .receipt_type(ty)
                    .map(|spelled| Spelling::Stable(format!("element {spelled}")))
            }
            IdKind::Declaration => {
                let record = self
                    .types
                    .declarations
                    .resolved
                    .declaration(DeclarationId::from_index(index)?)?;
                match record.role() {
                    DeclarationRole::Function
                    | DeclarationRole::Struct
                    | DeclarationRole::Enum
                    | DeclarationRole::Variant
                    | DeclarationRole::Interface
                    | DeclarationRole::Binding
                    | DeclarationRole::NamedConst => Some(Spelling::Stable(match record.key() {
                        crate::DeclarationKey::Item(item) => receipt_item(item).to_string(),
                        crate::DeclarationKey::Local {
                            item,
                            path,
                            ordinal,
                        } => crate::DeclarationKey::Local {
                            item: receipt_item(item),
                            path: path.clone(),
                            ordinal: *ordinal,
                        }
                        .to_string(),
                    })),
                    // An alias binds names only; every use names its target.
                    DeclarationRole::Alias => None,
                    _ => Some(Spelling::Local),
                }
            }
            IdKind::Constant => {
                let declaration = self.types.checked_constants.get(index)?.declaration;
                match self.receipt_spelling(IdKind::Declaration, declaration.index() as u64)? {
                    Spelling::Stable(spelled) => Some(Spelling::Stable(format!("const {spelled}"))),
                    Spelling::Local | Spelling::Numbered => None,
                }
            }
            // An interned proof path is numbered where the key first names it
            // and expanded there to the place it stands for, so the key reads
            // its structure and not the order the compilation interned it in.
            IdKind::CapturedPlace => {
                let (places, _) = self.types.captured_places.counts();
                (index < places).then_some(Spelling::Numbered)
            }
            IdKind::FormalOffset => {
                let (_, formal_offsets) = self.types.captured_places.counts();
                (index < formal_offsets).then_some(Spelling::Numbered)
            }
            // A set of places is the graph below its node, in whose order
            // the compilation made the nodes nothing is read.
            IdKind::Place => self
                .types
                .places
                .node_text(PlaceId::from_index(index)?)
                .map(|_| Spelling::Numbered),
            IdKind::Module => self
                .types
                .declarations
                .resolved
                .syntax()
                .classified_bundle()
                .source_bundle()
                .module(crate::ModuleId::from_index(index)?)
                .map(|module| Spelling::Stable(module.qualified_name())),
            // A node id is the occurrence identity of a captured value; its
            // path within its item is stable where the dense id is not.
            IdKind::Node => {
                let node = crate::syntax::NodeId::from_index(index)?;
                let path = self.types.declarations.tree.path(node).ok()?;
                self.types
                    .declarations
                    .resolved
                    .occurrence_key(path)
                    .filter(|key| !matches!(key.item, crate::ItemKey::Alias { .. }))
                    .map(|key| {
                        Spelling::Stable(format!(
                            "node {}",
                            crate::OccurrenceKey {
                                item: receipt_item(&key.item),
                                path: key.path,
                            }
                        ))
                    })
            }
            // Under the active rules a call names one only where a test
            // records, and no key stands for that.
            IdKind::FormalContract => {
                let draft = self.types.declarations.rule_set() == crate::RuleSet::Draft;
                let contracts = self.types.contracts.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                (draft && contracts.formal(index).is_some()).then_some(Spelling::Numbered)
            }
            IdKind::DerivedConst
            | IdKind::FunctionReference
            | IdKind::Source
            | IdKind::Scope
            | IdKind::Offset => None,
        }
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// The key resolution minted for every top-level item of this unit, by
    /// the item's ordinal among the root's children, as [`receipt_item`]
    /// spells it. An alias binds names only and no analysis reads a node of
    /// one, so an alias item has no spelling here.
    pub(super) fn receipt_items(&self) -> Result<ItemSpellings, CheckStop> {
        let count = self.tree.children(self.tree.root())?.len();
        let keys = (0..count)
            .map(|ordinal| {
                u32::try_from(ordinal)
                    .ok()
                    .and_then(|ordinal| self.resolved.item_key(ordinal))
                    .filter(|key| !matches!(key, crate::ItemKey::Alias { .. }))
            })
            .collect::<Vec<_>>();
        Ok(ItemSpellings {
            key: SpellingTable::new(
                keys.iter()
                    .map(|key| key.map(|key| receipt_item(key).to_string()))
                    .collect(),
            ),
            node: SpellingTable::new(
                keys.iter()
                    .map(|key| key.map(ToString::to_string))
                    .collect(),
            ),
        })
    }
}

/// A node path as a receipt names it: by its item's own key, which must name
/// that item alone, and its path below the item.
fn receipt_path(path: &NodePath, items: &ItemSpellings) -> Option<ReceiptNodePath> {
    let (item, components) = path.components.split_first()?;
    let spelling = items.node.spelling(*item)?;
    (items.node.ordinal(&spelling)? == *item).then(|| ReceiptNodePath {
        item: spelling,
        components: components.to_vec(),
    })
}

/// The node path a receipt names, in this unit's item order.
fn unit_path(path: &ReceiptNodePath, items: &ItemSpellings) -> Option<NodePath> {
    let mut components = vec![items.node.ordinal(&path.item)?];
    components.extend_from_slice(&path.components);
    Some(NodePath { components })
}

impl<'unit> TypeContext<'unit> {
    /// What the program table of `kind` holds at `position`, which a key of
    /// either rule set expands alike; the inner `None` for a kind with
    /// nothing to expand.
    fn table_entry(&self, kind: IdKind, position: usize) -> Option<Option<String>> {
        Some(Some(match kind {
            IdKind::Element => format!("element\n{:?}", self.elements.get(position)?),
            IdKind::Constant => self.receipt_constant(position)?,
            IdKind::CapturedPlace => {
                let id = CapturedPlaceId(u32::try_from(position).ok()?);
                format!("place\n{:?}", self.captured_places.place(id)?)
            }
            IdKind::Place => format!("place set\n{}", self.places.node_text(PlaceId::from_index(position)?)?),
            IdKind::FormalOffset => {
                let id = FormalOffsetId(u32::try_from(position).ok()?);
                format!("formal offset\n{:?}", self.captured_places.formal_offset(id)?)
            }
            _ => return Some(None),
        }))
    }
    fn receipt_constant(&self, position: usize) -> Option<String> {
        let CheckedConstant {
            // The key names it by its declaration.
            id: _,
            declaration,
            name,
            declared_type,
            ty,
            value,
        } = self.checked_constants.get(position)?;
        Some(format!("constant\n{declaration:?}\n{name:?}\n{declared_type:?}\n{ty:?}\n{value:?}"))
    }
    /// The stable spelling of one checked type [FN-2].
    fn receipt_type(&self, ty: CheckedType) -> Option<String> {
        self.stable_type_spelling(ty)
    }
}


#[cfg(test)]
mod tests {
    use super::{IdKind, Spelling, SpellingTable, StableText};
    use crate::semantic::places::CaptureId;
    use crate::syntax::NodeId;

    /// [MOD-8] dense top-level item order is not receipt identity, while
    /// a missing or ambiguous stable spelling cannot select an operation.
    #[test]
    fn retained_operation_items_rebind_after_reordering() {
        let old = SpellingTable::new(vec![Some("target".to_owned())]);
        let moved = SpellingTable::new(vec![
            Some("unrelated".to_owned()),
            Some("target".to_owned()),
        ]);
        let spelling = old.spelling(0).expect("old operation item");
        assert_eq!(moved.ordinal(&spelling), Some(1));
        assert_eq!(moved.ordinal("missing"), None);
        let ambiguous =
            SpellingTable::new(vec![Some("target".to_owned()), Some("target".to_owned())]);
        assert_eq!(ambiguous.ordinal(&spelling), None);
    }

    fn spelled(rendering: &str) -> Option<(String, Vec<(IdKind, u64)>)> {
        let mut text = StableText::default();
        text.push(
            rendering,
            &mut |kind, value| match kind {
                IdKind::Function => Some(Spelling::Stable(format!("fn{value}"))),
                IdKind::Declaration if value >= 100 => Some(Spelling::Local),
                IdKind::Declaration => Some(Spelling::Stable(format!("decl{value}"))),
                _ => None,
            },
            &mut |item| (item < 10).then(|| format!("item{item}")),
        )?;
        let named = text.named_since(0).to_vec();
        Some((text.into_text(), named))
    }

    /// Program-wide identities take their stable spelling, local ones their
    /// first-appearance ordinal, and node paths their item's identity.
    #[test]
    fn identities_are_respelled_and_locals_numbered_by_appearance() {
        let (text, named) = spelled(
            "Call { callee: FunctionId(3), binder: DeclarationId(140), again: DeclarationId(140), \
             other: DeclarationId(120), global: DeclarationId(7), at: NodePath { components: [4, 0, 2] }, \
             binding: BindingId(5), name: \"FunctionId(9)\" }",
        )
        .expect("every identity is spelled");
        assert_eq!(
            text,
            "Call { callee: FunctionId(fn3), binder: DeclarationId(local 0), again: \
             DeclarationId(local 0), other: DeclarationId(local 1), global: DeclarationId(decl7), \
             at: NodePath(item4/0/2), binding: BindingId(5), name: \"FunctionId(9)\" }"
        );
        assert_eq!(named, vec![(IdKind::Function, 3), (IdKind::Declaration, 7)]);
    }

    /// A source coordinate is dropped whole, and a capture's source
    /// occurrence, page extent or contract-read call is spelled as the node
    /// it names.
    #[test]
    fn coordinates_are_dropped_and_captures_spelled_by_node() {
        let erased = CaptureId::ContractRead {
            call: NodeId::from_index(88).expect("node index fits"),
            position: 2,
        };
        let page = CaptureId::PageExtent(88);
        let mut text = StableText::default();
        text.push(
            &format!(
                "Origin {{ coordinate: SyntaxCoordinate {{ source: SourceId(3), \
                 start: ByteOffset(120), end: ByteOffset(125) }}, capture: Source(88), \
                 page: {page:?}, erased: {erased:?}, constructor: Source(DeclarationId(4)) }}"
            ),
            &mut |kind, value| match kind {
                IdKind::Node => Some(Spelling::Stable(format!("node{value}"))),
                IdKind::Declaration => Some(Spelling::Stable(format!("decl{value}"))),
                _ => None,
            },
            &mut |_| None,
        )
        .expect("every identity is spelled");
        assert_eq!(
            text.into_text(),
            "Origin { coordinate: SyntaxCoordinate, capture: Source(node88), \
             page: PageExtent(node88), erased: ContractRead { call: NodeId(node88), position: 2 }, \
             constructor: Source(DeclarationId(decl4)) }"
        );
    }

    /// An interned proof path or parameter-relative suffix is numbered by
    /// first appearance, like any identity with no name of its own, and
    /// named for expansion once, so its dense value never enters a key.
    #[test]
    fn captured_places_are_numbered_by_first_appearance() {
        let mut text = StableText::default();
        text.push(
            "[Place(CapturedPlaceId(7)), Formal(FormalOffsetId(3)), \
             SupersededPlace(CapturedPlaceId(2)), Place(CapturedPlaceId(7))]",
            &mut |kind, _| {
                matches!(kind, IdKind::CapturedPlace | IdKind::FormalOffset)
                    .then_some(Spelling::Numbered)
            },
            &mut |_| None,
        )
        .expect("every identity is spelled");
        assert_eq!(
            text.named_since(0),
            [
                (IdKind::CapturedPlace, 7),
                (IdKind::FormalOffset, 3),
                (IdKind::CapturedPlace, 2)
            ]
        );
        assert_eq!(
            text.into_text(),
            "[Place(CapturedPlaceId(numbered 0)), Formal(FormalOffsetId(numbered 1)), \
             SupersededPlace(CapturedPlaceId(numbered 2)), Place(CapturedPlaceId(numbered 0))]"
        );
    }

    /// Two identities one stable spelling covers take distinct spellings in
    /// order of first appearance.
    #[test]
    fn identities_sharing_a_spelling_stay_apart() {
        let mut text = StableText::default();
        text.push(
            "[FunctionId(4), FunctionId(9), FunctionId(4)]",
            &mut |_, _| Some(Spelling::Stable("shared".to_owned())),
            &mut |_| None,
        )
        .expect("every identity is spelled");
        assert_eq!(
            text.into_text(),
            "[FunctionId(shared), FunctionId(shared#1), FunctionId(shared)]"
        );
    }

    /// A dense identity with no spelling, or an unknown identity newtype,
    /// leaves no key.
    #[test]
    fn an_unspelled_identity_leaves_no_key() {
        assert!(spelled("NominalId(2)").is_none());
        assert!(spelled("SomethingId(2)").is_none());
        assert!(spelled("NodePath { components: [12] }").is_none());
        assert!(spelled("Literal(12)").is_some());
    }
}
