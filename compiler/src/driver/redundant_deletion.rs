//! [DIAG-3] The request that deletes redundant source: over the sources of
//! one unit, it carries out the deletion of each rejection whose
//! disposition is redundant [DIAG-1], renders each changed source in its
//! canonical form [FORM-2], judges the result again, and repeats until no
//! redundant rejection remains. Each round that changes a source deletes a
//! test, a certificate or a row entry and adds none, so the request ends.
//!
//! Two of its deletions of a decided value `if` [OP-5, GIVE-1] depart from
//! the draft's DIAG-3, which says each round adds no source and the request
//! ends only when no redundant rejection remains. Where the kept branch
//! delivers through an `if` with no final `else` before more statements,
//! the request writes those statements as that `if`'s `else`, adding the
//! `else` and its braces. Where no deletion leaves the `let` a value form,
//! the request leaves the test in place and lists it, and ends when only
//! such tests are left, so a redundant rejection remains. The draft does not
//! yet say what its repair is in these cases, so both are this request's
//! provisional reading, not settled language behaviour
//! (`research/investigations/redundancy-on-values/RESULTS.md`, the section on
//! value `if`s).
//!
//! A rejection whose disposition is not redundant stops it: before any
//! deletion nothing is written, and after a round the rounds done are
//! written and the rejection reported. The request lists, and deletes
//! none of, the statements its deletions leave unreachable [FN-11], which
//! the next judgment rejects, and each `let` its deletions leave with no
//! read.
//!
//! The judgment is the caller's: until the new checker reports redundant
//! rejections, only the compiler's tests call the request, and it has no
//! command-line option.
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the request is reached only by the compiler's tests until the new checker supplies its judgment"
    )
)]

use super::{CompilationFailure, CompilationFailureKind, CompilationStage, CompilerLimits, FormatGrammar};
use super::{canonical_format, canonical_syntax};
use crate::resolution::{DeclarationRole, ResolvedTarget};
use crate::semantic::kernel::redundancy::{Deletion, Repair};
use crate::syntax::NodeId;
use crate::syntax::grammar::Production;
use crate::syntax::terminal::TerminalPredicate;
use crate::syntax::views::{ConditionalAlternative, SyntaxView};
use crate::{ResolutionOutcome, RuleSet, SourceBundle, SourceInput, SyntaxCoordinate, resolve};

/// The bytes `start..end` of the input whose ordinal is `source`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Span {
    pub(crate) source: usize,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// One judgment of the whole unit.
pub(crate) struct Judgment {
    /// The repair of each rejection whose disposition is redundant.
    pub(crate) redundant: Vec<Repair<Span>>,
    /// A rejection whose disposition is not redundant, which stops the
    /// request.
    pub(crate) other: Option<CompilationFailure>,
}

/// What one request did.
pub(crate) struct Outcome {
    /// Each input's bytes after the last round done: the canonical
    /// rendering of a changed source, the input's own bytes otherwise.
    pub(crate) sources: Vec<Vec<u8>>,
    /// The rounds done; none writes nothing.
    pub(crate) rounds: usize,
    /// The rejection whose disposition is not redundant that stopped it.
    pub(crate) rejection: Option<CompilationFailure>,
    /// Each statement a deletion left unreachable, as `path: statement`.
    pub(crate) unreachable: Vec<String>,
    /// Each `let` the deletions left with no read, as `path: name`; `None`
    /// where a round's sources do not resolve as one program, so no `let`
    /// could be listed.
    pub(crate) unread: Option<Vec<String>>,
    /// Each decided value `if` left in place, as `path: if condition`,
    /// because its kept branch delivers through a form that deleting the
    /// test leaves no value form for [GIVE-1].
    pub(crate) undeleted: Vec<String>,
}

/// What [`apply`] did.
pub(crate) struct Applied {
    /// Each input's bytes: the canonical rendering of a changed source, the
    /// input's own bytes otherwise.
    pub(crate) sources: Vec<Vec<u8>>,
    /// Each statement a deletion left unreachable, as `path: statement`.
    pub(crate) unreachable: Vec<String>,
    /// Each decided value `if` no deletion could resolve, as
    /// `path: if condition`.
    pub(crate) undeleted: Vec<String>,
    /// The bytes of the inputs the edits made delete outright, not carried
    /// into what replaces them: a deleted test's condition and dead branch,
    /// a certificate's steps, a row entry, an unreachable statement.
    pub(crate) removed: Vec<Span>,
}

/// Which deletions [`apply`] makes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Carried {
    /// Each repair's deletion alone, as the request makes it.
    Deletion,
    /// Each repair's deletion and each statement it leaves unreachable, as
    /// the repair's words direct.
    Whole,
}

/// Runs the request over `inputs`, with `judge` judging the whole unit
/// before each round [DIAG-3].
///
/// A round that leaves only decided value `if`s no deletion can resolve
/// ends it, with them listed, though their rejections remain: a provisional
/// reading of DIAG-3, as the module's documentation says.
///
/// # Errors
///
/// A source that does not render after a round's deletions, or a round that
/// deletes nothing and leaves nothing listed, which would be a defect of
/// the judgment or the deletion.
pub(crate) fn delete_redundant(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    judge: &mut dyn FnMut(&[SourceInput<'_>]) -> Judgment,
) -> Result<Outcome, CompilationFailure> {
    let mut outcome = Outcome {
        sources: inputs.iter().map(|input| input.bytes().to_vec()).collect(),
        rounds: 0,
        rejection: None,
        unreachable: Vec::new(),
        unread: Some(Vec::new()),
        undeleted: Vec::new(),
    };
    loop {
        let current = with_bytes(inputs, &outcome.sources);
        let judgment = judge(&current);
        if let Some(other) = judgment.other {
            outcome.rejection = Some(other);
            return Ok(outcome);
        }
        if judgment.redundant.is_empty() {
            return Ok(outcome);
        }
        let applied = apply(&current, &judgment.redundant, Carried::Deletion, limits)?;
        for test in applied.undeleted {
            if !outcome.undeleted.contains(&test) {
                outcome.undeleted.push(test);
            }
        }
        let next = applied.sources;
        if next == outcome.sources {
            if outcome.undeleted.is_empty() {
                return Err(defect("a round of the redundant deletion request deleted nothing"));
            }
            return Ok(outcome);
        }
        outcome.unread = match (outcome.unread, left_unread(&current, &applied.removed, limits)) {
            (Some(mut listed), Some(found)) => {
                listed.extend(found);
                Some(listed)
            }
            _ => None,
        };
        outcome.unreachable.extend(applied.unreachable);
        outcome.sources = next;
        outcome.rounds += 1;
    }
}

fn with_bytes<'b>(inputs: &[SourceInput<'b>], sources: &'b [Vec<u8>]) -> Vec<SourceInput<'b>> {
    inputs
        .iter()
        .zip(sources)
        .map(|(input, bytes)| input.with_bytes(bytes))
        .collect()
}

fn defect(message: &str) -> CompilationFailure {
    CompilationFailure::new(CompilationStage::CanonicalSource, CompilationFailureKind::Compiler, message)
}

/// One replacement of the bytes `start..end` of a source by `text`, with
/// the ranges of those bytes that `text` does not carry.
struct Edit {
    start: usize,
    end: usize,
    text: Vec<u8>,
    removed: Vec<(usize, usize)>,
}

impl Edit {
    /// An edit whose `text` carries none of the bytes it replaces.
    fn whole(start: usize, end: usize, text: Vec<u8>) -> Self {
        Self {
            start,
            end,
            text,
            removed: vec![(start, end)],
        }
    }

    /// An edit of `start..end` whose `text` carries the ranges `kept` of
    /// it, all other bytes of `removed_within` removed.
    fn keeping(
        start: usize,
        end: usize,
        text: Vec<u8>,
        removed_within: (usize, usize),
        mut kept: Vec<(usize, usize)>,
    ) -> Self {
        kept.sort_unstable();
        let mut removed = Vec::new();
        let mut from = removed_within.0;
        for (kept_start, kept_end) in kept {
            if from < kept_start {
                removed.push((from, kept_start));
            }
            from = from.max(kept_end);
        }
        if from < removed_within.1 {
            removed.push((from, removed_within.1));
        }
        Self {
            start,
            end,
            text,
            removed,
        }
    }
}

/// Carries out `repairs` over `inputs`, each changed source rendered in its
/// canonical form, with each statement a deletion leaves unreachable as
/// `path: statement`. Of two deletions that overlap, the earlier is made and
/// the later waits for the next round's judgment. An `else` the deletions
/// leave empty is deleted, and one they leave holding only an `if`
/// statement is written as the chain's next link [GRAM-6].
///
/// # Errors
///
/// A repair whose site names no construct of its kind, or a changed source
/// that does not render.
pub(crate) fn apply(
    inputs: &[SourceInput<'_>],
    repairs: &[Repair<Span>],
    carried: Carried,
    limits: CompilerLimits,
) -> Result<Applied, CompilationFailure> {
    let mut edits: Vec<Vec<Edit>> = inputs.iter().map(|_| Vec::new()).collect();
    let mut unreachable = Vec::new();
    let mut undeleted = Vec::new();
    let units = inputs
        .iter()
        .map(|input| {
            let bundle = SourceBundle::with_limits(std::slice::from_ref(input), limits.source)
                .map_err(CompilationFailure::source_envelope)?;
            canonical_syntax(&bundle, limits, false)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let views = units
        .iter()
        .map(|unit| SyntaxView::new(unit).map_err(|_| defect("a source's syntax has no view")))
        .collect::<Result<Vec<_>, _>>()?;
    let sources = Sources { inputs, views: &views };
    for repair in repairs {
        let Some(deletion) = sources.deletion(&repair.deletion)? else {
            if let Deletion::ResolveValueIf { link, .. } = &repair.deletion {
                let node = sources.at(*link, &[Production::ValueIf])?;
                let bytes = sources.bytes(link.source, node)?;
                let test = bytes.split(|byte| *byte == b'{').next().unwrap_or_default().trim_ascii();
                undeleted.push(format!(
                    "{}: {}",
                    inputs[link.source].display_path(),
                    String::from_utf8_lossy(test)
                ));
            }
            continue;
        };
        for (source, edit) in deletion {
            edits[source].push(edit);
        }
        for statement in &repair.then_unreachable {
            let bytes = &inputs[statement.source].bytes()[statement.start..statement.end];
            unreachable.push(format!(
                "{}: {}",
                inputs[statement.source].display_path(),
                String::from_utf8_lossy(bytes)
            ));
            if carried == Carried::Whole {
                edits[statement.source].push(Edit::whole(statement.start, statement.end, Vec::new()));
            }
        }
    }
    let mut rendered = Vec::new();
    let mut removed = Vec::new();
    for (source, (input, mut edits)) in inputs.iter().zip(edits).enumerate() {
        if edits.is_empty() {
            rendered.push(input.bytes().to_vec());
            continue;
        }
        edits.sort_by_key(|edit| (edit.start, std::cmp::Reverse(edit.end)));
        let mut kept: Vec<Edit> = Vec::new();
        for edit in edits {
            if kept.last().is_none_or(|last| last.end <= edit.start) {
                kept.push(edit);
            }
        }
        let mut bytes = input.bytes().to_vec();
        for edit in kept.into_iter().rev() {
            removed.extend(edit.removed.iter().map(|&(start, end)| Span { source, start, end }));
            bytes.splice(edit.start..edit.end, edit.text).for_each(drop);
        }
        rendered.push(chained(input, bytes, limits)?);
    }
    Ok(Applied {
        sources: rendered,
        unreachable,
        removed,
        undeleted,
    })
}

/// The canonical rendering [FORM-2] of `bytes`, the source `input` after
/// a round's deletions, with each `else` of an `if` statement left empty
/// deleted and each `else` left holding only an `if` statement written as
/// the chain's next link, one at a time until none is left [GRAM-6]. A
/// value `if`'s `else` is rewritten only where the `if` it holds has an
/// `else`: an empty one, or one holding only an `if` with no `else`, cannot
/// deliver, which GIVE-1 judges. Each rewrite is judged on the canonical
/// rendering, the one layout the syntax admits.
fn chained(input: &SourceInput<'_>, bytes: Vec<u8>, limits: CompilerLimits) -> Result<Vec<u8>, CompilationFailure> {
    let rendered = |bytes: &[u8]| -> Result<Vec<u8>, CompilationFailure> {
        let formatted = canonical_format(&[input.with_bytes(bytes)], FormatGrammar::Program, limits)?;
        let [source] = <[crate::RenderedSource; 1]>::try_from(formatted)
            .map_err(|_| defect("one source renders as one source"))?;
        Ok(source.bytes)
    };
    let mut bytes = rendered(&bytes)?;
    loop {
        let edit = {
            let inputs = [input.with_bytes(&bytes)];
            let bundle =
                SourceBundle::with_limits(&inputs, limits.source).map_err(CompilationFailure::source_envelope)?;
            let unit = canonical_syntax(&bundle, limits, false)?;
            let view = SyntaxView::new(&unit).map_err(|_| defect("a source's syntax has no view"))?;
            let sources = Sources {
                inputs: &inputs,
                views: std::slice::from_ref(&view),
            };
            sources.unchained()?
        };
        let Some(edit) = edit else {
            return Ok(bytes);
        };
        bytes.splice(edit.start..edit.end, edit.text).for_each(drop);
        bytes = rendered(&bytes)?;
    }
}

/// The sources of one unit with each one's syntax.
struct Sources<'a, 'i, 'u> {
    inputs: &'a [SourceInput<'i>],
    views: &'a [SyntaxView<'u>],
}

impl Sources<'_, '_, '_> {
    fn bytes(&self, source: usize, node: NodeId) -> Result<&[u8], CompilationFailure> {
        let (start, end) = self.extent(source, node)?;
        Ok(&self.inputs[source].bytes()[start..end])
    }

    fn extent(&self, source: usize, node: NodeId) -> Result<(usize, usize), CompilationFailure> {
        let coordinate = self.views[source]
            .coordinate(node)
            .map_err(|_| defect("a node has no extent"))?;
        let offset = |at: u64| usize::try_from(at).map_err(|_| defect("an offset outside memory"));
        Ok((offset(coordinate.start().value())?, offset(coordinate.end().value())?))
    }

    fn production(&self, source: usize, node: NodeId) -> Result<Production, CompilationFailure> {
        self.views[source]
            .production(node)
            .map_err(|_| defect("a node has no production"))
    }

    fn parent(&self, source: usize, node: NodeId) -> Result<Option<NodeId>, CompilationFailure> {
        self.views[source].parent(node).map_err(|_| defect("a node has no parent"))
    }

    /// Every node of a source, parents first.
    fn nodes(&self, source: usize) -> Result<Vec<NodeId>, CompilationFailure> {
        let view = &self.views[source];
        let mut found = Vec::new();
        let mut stack = vec![view.root()];
        while let Some(node) = stack.pop() {
            found.push(node);
            let children = view.children(node).map_err(|_| defect("a node has no children"))?;
            stack.extend(children.iter().rev().copied());
        }
        Ok(found)
    }

    /// The innermost node of one of `productions` whose extent is `span`,
    /// or else the first such node below the outermost node whose extent is
    /// `span`: a statement's site may name the statement or what it holds.
    fn at(&self, span: Span, productions: &[Production]) -> Result<NodeId, CompilationFailure> {
        let mut found = None;
        let mut outermost = None;
        for node in self.nodes(span.source)? {
            // A node that covers no source bytes, such as an empty
            // repetition, has no extent and is no site.
            if self.extent(span.source, node).ok() != Some((span.start, span.end)) {
                continue;
            }
            outermost.get_or_insert(node);
            if productions.contains(&self.production(span.source, node)?) {
                found = Some(node);
            }
        }
        if let Some(node) = found {
            return Ok(node);
        }
        let outermost = outermost.ok_or_else(|| defect("a repair's site names no construct"))?;
        for node in self.nodes_under(span.source, outermost)? {
            if productions.contains(&self.production(span.source, node)?) {
                return Ok(node);
            }
        }
        Err(defect("a repair's site names no construct of its kind"))
    }

    /// The statements' bytes, one per line.
    fn statements(&self, source: usize, statements: &[NodeId]) -> Result<Vec<u8>, CompilationFailure> {
        let mut text = Vec::new();
        for statement in statements {
            text.extend_from_slice(self.bytes(source, *statement)?);
            text.push(b'\n');
        }
        Ok(text)
    }

    fn braced(&self, source: usize, statements: &[NodeId]) -> Result<Vec<u8>, CompilationFailure> {
        let mut text = b"{\n".to_vec();
        text.extend(self.statements(source, statements)?);
        text.push(b'}');
        Ok(text)
    }

    /// The first edit, in source order, that writes an `else` of the source
    /// `0` in the form GRAM-6 admits: an `if` statement's empty `else`
    /// deleted, or an `else` that holds only an `if` statement replaced by
    /// that statement as the chain's next link.
    fn unchained(&self) -> Result<Option<Edit>, CompilationFailure> {
        let source = 0;
        let bytes = self.inputs[source].bytes();
        for node in self.nodes(source)? {
            let production = self.production(source, node)?;
            if !matches!(production, Production::IfStmt | Production::ValueIf) {
                continue;
            }
            let ConditionalAlternative::Block(statements) = self.views[source]
                .conditional_blocks(node)
                .map_err(|_| defect("a link has no blocks"))?
                .alternative
            else {
                continue;
            };
            let (_, end) = self.extent(source, node)?;
            let close = bytes[..end].trim_ascii_end();
            match statements.as_slice() {
                [] if production == Production::IfStmt => {
                    let cut = close
                        .strip_suffix(b"}")
                        .map(<[u8]>::trim_ascii_end)
                        .and_then(|open| open.strip_suffix(b"{"))
                        .map(<[u8]>::trim_ascii_end)
                        .and_then(|keyword| keyword.strip_suffix(b"else"))
                        .ok_or_else(|| defect("an empty `else` is not written `else {}`"))?
                        .trim_ascii_end()
                        .len();
                    // Only `else` and its braces go, which no use reads.
                    return Ok(Some(Edit {
                        start: cut,
                        end,
                        text: Vec::new(),
                        removed: Vec::new(),
                    }));
                }
                [only] => {
                    let inner = self.inner(source, *only)?;
                    if self.production(source, inner)? != Production::IfStmt
                        || (production == Production::ValueIf && self.chain(source, inner)?.1.is_none())
                    {
                        continue;
                    }
                    let (start, _) = self.extent(source, *only)?;
                    let open = bytes[..start]
                        .trim_ascii_end()
                        .strip_suffix(b"{")
                        .ok_or_else(|| defect("an `else` block does not open with `{`"))?
                        .len();
                    return Ok(Some(Edit {
                        start: open,
                        end,
                        text: self.bytes(source, inner)?.to_vec(),
                        removed: Vec::new(),
                    }));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// The edits one deletion makes, by source; `None` for a decided value
    /// `if` whose kept branch delivers through a form no deletion can bind.
    fn deletion(&self, deletion: &Deletion<Span>) -> Result<Option<Vec<(usize, Edit)>>, CompilationFailure> {
        match deletion {
            Deletion::RemoveTest { link, keep } => {
                // A later link of a value `if` chain is a `value_if` [GRAM-7].
                let node = self.at(*link, &[Production::IfStmt, Production::ValueIf])?;
                Ok(self.test(*link, node, *keep, false)?.map(|edit| vec![(link.source, edit)]))
            }
            Deletion::ResolveValueIf { link, keep } => {
                let node = self.at(*link, &[Production::ValueIf])?;
                Ok(self.test(*link, node, *keep, true)?.map(|edit| vec![(link.source, edit)]))
            }
            Deletion::RemoveUseBlock { invariant } => {
                let node = self.at(*invariant, &[Production::InvariantStmt])?;
                let (start, end) = self.extent(invariant.source, node)?;
                let bytes = self.bytes(invariant.source, node)?;
                let open = bytes
                    .iter()
                    .position(|byte| *byte == b'{')
                    .ok_or_else(|| defect("an invariant with no certificate"))?;
                Ok(Some(vec![(
                    invariant.source,
                    Edit::whole(start + bytes[..open].trim_ascii_end().len(), end, b";".to_vec()),
                )]))
            }
            Deletion::RemoveRowEntry { entry } => self.row_entry(*entry).map(Some),
        }
    }

    /// The edit that deletes the test of the link `node`, keeping the branch
    /// `keep` selects; `None` where the link binds a `let` that no deletion
    /// can bind to what the kept branch delivers.
    fn test(&self, site: Span, node: NodeId, keep: bool, value: bool) -> Result<Option<Edit>, CompilationFailure> {
        let source = site.source;
        let (start, end) = self.extent(source, node)?;
        let link = Span { source, start, end };
        let blocks = self.views[source]
            .conditional_blocks(node)
            .map_err(|_| defect("a link has no blocks"))?;
        let parent = self.parent(source, node)?.ok_or_else(|| defect("a link has no parent"))?;
        let chained = matches!(self.production(source, parent)?, Production::IfStmt | Production::ValueIf);
        // Every edit below carries the kept branch, or the next link, and
        // removes the rest of the link: its test and its dead branch.
        let extents = |nodes: &[NodeId]| -> Result<Vec<(usize, usize)>, CompilationFailure> {
            nodes.iter().map(|node| self.extent(source, *node)).collect()
        };
        let edit = |start: usize, end: usize, text: Vec<u8>, kept: Vec<(usize, usize)>| {
            Edit::keeping(start, end, text, (link.start, link.end), kept)
        };
        if chained {
            let (text, kept) = match (keep, &blocks.alternative) {
                (true, _) => (
                    self.braced(source, &blocks.then_statements)?,
                    extents(&blocks.then_statements)?,
                ),
                (false, ConditionalAlternative::Block(statements)) => {
                    (self.braced(source, statements)?, extents(statements)?)
                }
                (false, ConditionalAlternative::Chain(next)) => {
                    (self.bytes(source, *next)?.to_vec(), extents(&[*next])?)
                }
                (false, ConditionalAlternative::Absent) => {
                    // The link leaves its chain with its `else`.
                    let before = &self.inputs[source].bytes()[..link.start];
                    let start = before.trim_ascii_end().strip_suffix(b"else").map_or(link.start, |kept| {
                        kept.trim_ascii_end().len()
                    });
                    return Ok(Some(edit(start, link.end, Vec::new(), Vec::new())));
                }
            };
            return Ok(Some(edit(link.start, link.end, text, kept)));
        }
        let kept = match (keep, &blocks.alternative) {
            (true, _) => Some(blocks.then_statements.clone()),
            (false, ConditionalAlternative::Block(statements)) => Some(statements.clone()),
            (false, ConditionalAlternative::Chain(next)) => {
                // The next link takes the first link's place.
                let text = self.bytes(source, *next)?.to_vec();
                return Ok(Some(edit(link.start, link.end, text, extents(&[*next])?)));
            }
            (false, ConditionalAlternative::Absent) => None,
        };
        let kept = kept.unwrap_or_default();
        let carried = extents(&kept)?;
        let statement = self.statement(source, node)?;
        let (start, end) = self.extent(source, statement)?;
        if !value {
            return Ok(Some(edit(start, end, self.statements(source, &kept)?, carried)));
        }
        // A value `if` binds a `let` [GIVE-1]: the kept statements before
        // the first that delivers go before the binding, which takes what
        // delivers. A branch none of whose statements delivers never reaches
        // the binding's continuation, and its statements take the `let`'s
        // place.
        let Some(first) = kept
            .iter()
            .map(|statement| self.delivering(source, *statement))
            .collect::<Result<Vec<_>, _>>()?
            .iter()
            .position(|delivering| *delivering)
        else {
            return Ok(Some(edit(start, end, self.statements(source, &kept)?, carried)));
        };
        let Some(initializer) = self.initializer(source, &kept[first..])? else {
            return Ok(None);
        };
        let mut text = self.statements(source, &kept[..first])?;
        text.extend_from_slice(&self.inputs[source].bytes()[start..link.start]);
        text.extend(initializer);
        // The initializer carries every kept statement from the first that
        // delivers on, a lone `give` without its keyword, which no use reads.
        Ok(Some(edit(start, end, text, carried)))
    }

    /// What a `let` binds for the statements `rest` of a kept value branch,
    /// the first of which delivers [GIVE-1]: a lone `give`'s datum; a lone
    /// `if` with an `else`, or a lone `match`, as the binding's value form;
    /// and an `if` chain every then branch of which never continues,
    /// followed by statements, with those statements moved to the end of its
    /// final `else`, or written as its `else` where it has none, which adds
    /// the `else` and its braces. `None` for any other: a delivery through a
    /// `loop`, an `atomic` block, or a branch that can continue before more
    /// statements has no value form that deleting the test leaves. Both
    /// departures from the draft's DIAG-3 are provisional, as the module's
    /// documentation says.
    fn initializer(&self, source: usize, rest: &[NodeId]) -> Result<Option<Vec<u8>>, CompilationFailure> {
        let Some((&first, after)) = rest.split_first() else {
            return Ok(None);
        };
        let inner = self.inner(source, first)?;
        let bytes = self.bytes(source, inner)?;
        match self.production(source, inner)? {
            Production::GiveStmt if after.is_empty() => {
                let datum = bytes
                    .strip_prefix(b"give")
                    .and_then(|rest| rest.trim_ascii().strip_suffix(b";"))
                    .ok_or_else(|| defect("a delivery is not a `give`"))?;
                let mut text = datum.trim_ascii().to_vec();
                text.push(b';');
                Ok(Some(text))
            }
            Production::MatchStmt if after.is_empty() => Ok(Some(bytes.to_vec())),
            Production::IfStmt => {
                let (thens_end, last) = self.chain(source, inner)?;
                match (after.is_empty(), last) {
                    (true, Some(_)) => Ok(Some(bytes.to_vec())),
                    (false, None) if thens_end => {
                        let mut text = bytes.to_vec();
                        text.extend_from_slice(b" else ");
                        text.extend(self.braced(source, after)?);
                        Ok(Some(text))
                    }
                    (false, Some(_)) if thens_end => {
                        // The final `else` block's closing brace ends the
                        // chain; the statements go before it.
                        let Some((b'}', open)) = bytes.split_last() else {
                            return Err(defect("a chain does not end at its final block"));
                        };
                        let mut text = open.to_vec();
                        text.push(b'\n');
                        text.extend(self.statements(source, after)?);
                        text.push(b'}');
                        Ok(Some(text))
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Of the `if` chain whose first link is `node`: whether every link's
    /// then branch never continues [GIVE-1], and the chain's final link
    /// when the chain ends in a braced `else`.
    fn chain(&self, source: usize, node: NodeId) -> Result<(bool, Option<NodeId>), CompilationFailure> {
        let mut link = node;
        let mut thens_end = true;
        loop {
            let blocks = self.views[source]
                .conditional_blocks(link)
                .map_err(|_| defect("a link has no blocks"))?;
            thens_end &= self.block_ends(source, &blocks.then_statements)?;
            match blocks.alternative {
                ConditionalAlternative::Absent => return Ok((thens_end, None)),
                ConditionalAlternative::Block(_) => return Ok((thens_end, Some(link))),
                ConditionalAlternative::Chain(next) => link = next,
            }
        }
    }

    /// Whether a block's statements never continue past it: its final
    /// statement never does [GIVE-1].
    fn block_ends(&self, source: usize, statements: &[NodeId]) -> Result<bool, CompilationFailure> {
        match statements.last() {
            Some(last) => self.ends(source, *last),
            None => Ok(false),
        }
    }

    /// Whether a statement never continues to the next, by GIVE-1's
    /// structural last-statement recursion: a `give`, `return`, `break` or
    /// `continue`; an `if` with an `else` both of whose branches never
    /// continue; a `match` none of whose arms does; an `atomic` block that
    /// never does; and a `loop` no `break` resolves to, which has no edge to
    /// its normal successor [FN-1].
    fn ends(&self, source: usize, statement: NodeId) -> Result<bool, CompilationFailure> {
        let inner = self.inner(source, statement)?;
        let children = |node: NodeId| -> Result<Vec<NodeId>, CompilationFailure> {
            Ok(self.views[source]
                .children(node)
                .map_err(|_| defect("a node has no children"))?
                .to_vec())
        };
        let statements = |node: NodeId| -> Result<Vec<NodeId>, CompilationFailure> {
            Ok(children(node)?
                .into_iter()
                .filter(|child| self.production(source, *child).is_ok_and(|production| production == Production::Stmt))
                .collect())
        };
        match self.production(source, inner)? {
            Production::GiveStmt | Production::ReturnStmt | Production::BreakStmt | Production::ContinueStmt => Ok(true),
            Production::IfStmt => {
                let (thens_end, last) = self.chain(source, inner)?;
                let Some(last) = last else {
                    return Ok(false);
                };
                let ConditionalAlternative::Block(final_block) = self.views[source]
                    .conditional_blocks(last)
                    .map_err(|_| defect("a link has no blocks"))?
                    .alternative
                else {
                    return Err(defect("a chain's final link has no braced `else`"));
                };
                Ok(thens_end && self.block_ends(source, &final_block)?)
            }
            Production::MatchStmt => {
                for arm in children(inner)? {
                    if self.production(source, arm)? == Production::Arm && !self.block_ends(source, &statements(arm)?)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Production::AtomicStmt => self.block_ends(source, &statements(inner)?),
            Production::LoopStmt => Ok(!self
                .nodes_under(source, inner)?
                .into_iter()
                .any(|node| self.production(source, node).is_ok_and(|production| production == Production::BreakStmt))),
            _ => Ok(false),
        }
    }

    /// Whether a `break` resolves to the loop `node` [TYPE-6], giving it an
    /// edge to its normal successor [FN-1]: an unlabeled `break` whose
    /// nearest enclosing loop is `node`, or a labeled one for which `node` is
    /// the nearest enclosing loop that writes its label. A `break` that ends
    /// an inner loop, or leaves `node` for an outer one, does not.
    fn exits(&self, source: usize, node: NodeId) -> Result<bool, CompilationFailure> {
        for candidate in self.nodes_under(source, node)? {
            if self.production(source, candidate)? != Production::BreakStmt {
                continue;
            }
            let label = self.label(source, candidate)?;
            let mut current = candidate;
            while current != node {
                current = self
                    .parent(source, current)?
                    .ok_or_else(|| defect("a `break` stands outside its loop"))?;
                if matches!(self.production(source, current)?, Production::LoopStmt | Production::ForStmt)
                    && (label.is_none() || self.label(source, current)? == label)
                {
                    if current == node {
                        return Ok(true);
                    }
                    break;
                }
            }
        }
        Ok(false)
    }

    /// The label a loop or a `break` writes, if any.
    fn label(&self, source: usize, node: NodeId) -> Result<Option<Vec<u8>>, CompilationFailure> {
        let view = &self.views[source];
        view.direct_token_with(node, TerminalPredicate::Label)
            .map_err(|_| defect("a node has two labels"))?
            .map(|token| {
                view.token_bytes(token)
                    .map(<[u8]>::to_vec)
                    .map_err(|_| defect("a label has no bytes"))
            })
            .transpose()
    }

    /// Whether a statement of a value branch holds a `give` that delivers to
    /// the branch's binding: one no nested value initializer holds [GIVE-1].
    fn delivering(&self, source: usize, statement: NodeId) -> Result<bool, CompilationFailure> {
        for node in self.nodes_under(source, statement)? {
            if self.production(source, node)? != Production::GiveStmt {
                continue;
            }
            let mut current = node;
            let mut nested = false;
            while current != statement {
                current = self
                    .parent(source, current)?
                    .ok_or_else(|| defect("a `give` stands outside its statement"))?;
                nested |= matches!(self.production(source, current)?, Production::ValueIf | Production::ValueMatch);
            }
            if !nested {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The statement node that holds `node`.
    fn statement(&self, source: usize, node: NodeId) -> Result<NodeId, CompilationFailure> {
        let mut current = node;
        while self.production(source, current)? != Production::Stmt {
            current = self
                .parent(source, current)?
                .ok_or_else(|| defect("a link stands in no statement"))?;
        }
        Ok(current)
    }

    /// The node of a statement's own form, such as its `give_stmt`.
    fn inner(&self, source: usize, statement: NodeId) -> Result<NodeId, CompilationFailure> {
        self.views[source]
            .children(statement)
            .map_err(|_| defect("a statement has no children"))?
            .first()
            .copied()
            .ok_or_else(|| defect("a statement has no form"))
    }

    /// The edits that delete an effect-row entry from its row and, where the
    /// row is a module-level function's, the same entry from the row of the
    /// module-level function of the same name in a source of the same
    /// module with the other role: a definition's interface declaration, or
    /// an interface declaration's definition [MOD-7]. An interface member's
    /// or a function parameter's signature [GRAM-2] corresponds to no
    /// declaration of another source.
    fn row_entry(&self, entry: Span) -> Result<Vec<(usize, Edit)>, CompilationFailure> {
        let node = self.at(entry, &[Production::Effect])?;
        let spelling = self.bytes(entry.source, node)?.to_vec();
        let mut edits = vec![(entry.source, self.entry_edit(entry.source, node)?)];
        let function = self.function_of(entry.source, node)?;
        if !self.module_level(entry.source, function)? {
            return Ok(edits);
        }
        let name = self.signature_name(entry.source, function)?;
        let own = &self.inputs[entry.source];
        let counterparts = (0..self.inputs.len()).filter(|source| {
            let input = &self.inputs[*source];
            input.module() == own.module() && input.role() != own.role()
        });
        for source in counterparts {
            for signature in self.nodes(source)? {
                if !self.module_level(source, signature)? || self.signature_name(source, signature)? != name {
                    continue;
                }
                for candidate in self.nodes_under(source, signature)? {
                    if self.production(source, candidate)? == Production::Effect
                        && self.function_of(source, candidate)? == signature
                        && self.bytes(source, candidate)? == spelling.as_slice()
                    {
                        edits.push((source, self.entry_edit(source, candidate)?));
                    }
                }
            }
        }
        Ok(edits)
    }

    /// Whether `node` is a module-level function: a `fn_decl` an item holds
    /// [GRAM-2].
    fn module_level(&self, source: usize, node: NodeId) -> Result<bool, CompilationFailure> {
        if self.production(source, node)? != Production::FnDecl {
            return Ok(false);
        }
        match self.parent(source, node)? {
            Some(parent) => Ok(self.production(source, parent)? == Production::Item),
            None => Ok(false),
        }
    }

    fn nodes_under(&self, source: usize, node: NodeId) -> Result<Vec<NodeId>, CompilationFailure> {
        let view = &self.views[source];
        let mut found = Vec::new();
        let mut stack = vec![node];
        while let Some(node) = stack.pop() {
            found.push(node);
            let children = view.children(node).map_err(|_| defect("a node has no children"))?;
            stack.extend(children.iter().rev().copied());
        }
        Ok(found)
    }

    /// The edit that deletes one entry with its separator, or writes `pure`
    /// for the row's last entry.
    fn entry_edit(&self, source: usize, entry: NodeId) -> Result<Edit, CompilationFailure> {
        let row = self.parent(source, entry)?.ok_or_else(|| defect("an entry stands in no row"))?;
        let entries = self.views[source]
            .children(row)
            .map_err(|_| defect("a row has no entries"))?
            .iter()
            .copied()
            .filter(|child| self.production(source, *child).is_ok_and(|production| production == Production::Effect))
            .collect::<Vec<_>>();
        let position = entries
            .iter()
            .position(|candidate| *candidate == entry)
            .ok_or_else(|| defect("an entry is not in its row"))?;
        let (start, end) = self.extent(source, entry)?;
        if entries.len() == 1 {
            let (start, end) = self.extent(source, row)?;
            return Ok(Edit::whole(start, end, b"pure".to_vec()));
        }
        Ok(match entries.get(position + 1) {
            Some(next) => Edit::whole(start, self.extent(source, *next)?.0, Vec::new()),
            None => Edit::whole(self.extent(source, entries[position - 1])?.1, end, Vec::new()),
        })
    }

    /// The innermost function declaration or signature that holds `node`.
    fn function_of(&self, source: usize, node: NodeId) -> Result<NodeId, CompilationFailure> {
        let mut current = node;
        while !matches!(self.production(source, current)?, Production::FnDecl | Production::FnSig) {
            current = self
                .parent(source, current)?
                .ok_or_else(|| defect("an entry stands in no signature"))?;
        }
        Ok(current)
    }

    fn signature_name(&self, source: usize, signature: NodeId) -> Result<Vec<u8>, CompilationFailure> {
        let view = &self.views[source];
        let identifier = *view
            .direct_identifiers(signature)
            .map_err(|_| defect("a signature has no name"))?
            .first()
            .ok_or_else(|| defect("a signature has no name"))?;
        view.token_bytes(identifier)
            .map(<[u8]>::to_vec)
            .map_err(|_| defect("a signature's name has no bytes"))
    }
}

/// Each `let` of `inputs` that some use reads and that the bytes `removed`
/// leave with no read, the `let` itself kept, as `path: name`; `None` where
/// the sources do not resolve as one program. A `let` is told apart from
/// another of its spelling by its declaration, not by its name.
fn left_unread(inputs: &[SourceInput<'_>], removed: &[Span], limits: CompilerLimits) -> Option<Vec<String>> {
    let bundle = SourceBundle::with_prelude_under(inputs, limits.source, RuleSet::Active).ok()?;
    let canonical = canonical_syntax(&bundle, limits, false).ok()?;
    let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
        return None;
    };
    let span = |coordinate: SyntaxCoordinate| -> Option<Span> {
        Some(Span {
            source: usize::try_from(coordinate.source().ordinal()).ok()?,
            start: usize::try_from(coordinate.start().value()).ok()?,
            end: usize::try_from(coordinate.end().value()).ok()?,
        })
    };
    let gone = |at: Span| {
        removed
            .iter()
            .any(|span| span.source == at.source && span.start <= at.start && at.end <= span.end)
    };
    // For each declaration a use reads: whether a read stays, and whether
    // one goes.
    let mut reads = std::collections::HashMap::new();
    for record in resolved.lexical_uses() {
        let ResolvedTarget::Source { declaration, .. } = record.target() else {
            continue;
        };
        let at = span(record.origin().coordinate())?;
        let (stays, goes) = reads.entry(declaration).or_insert((false, false));
        if gone(at) {
            *goes = true;
        } else {
            *stays = true;
        }
    }
    let mut unread = Vec::new();
    for declaration in resolved.declarations() {
        if declaration.role() != DeclarationRole::Let || reads.get(&declaration.id()) != Some(&(false, true)) {
            continue;
        }
        let at = span(declaration.origin().coordinate())?;
        let Some(input) = inputs.get(at.source) else {
            continue;
        };
        if !gone(at) {
            unread.push(format!("{}: {}", input.display_path(), declaration.spelling()));
        }
    }
    Some(unread)
}
