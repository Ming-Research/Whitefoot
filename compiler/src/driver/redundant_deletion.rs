//! [DIAG-3] The request that deletes redundant source: over the sources of
//! one unit, it carries out the deletion of each rejection whose
//! disposition is redundant [DIAG-1], renders each changed source in its
//! canonical form [FORM-2], judges the result again, and repeats until no
//! redundant rejection remains. Each round that changes a source deletes a
//! test, a certificate or a row entry and adds none, so the request ends.
//!
//! A deletion writes nothing in the place of what it deletes, so it carries
//! out no decided condition [OP-5]: one whose kept branch leaves the `let` no
//! form it can take or would declare a name twice, and one whose deletion
//! would lose a call the condition makes or delay a release that does work or
//! a join. Such a test stays in place, is listed for a person to rewrite as
//! the repair's words direct, and stops nothing; the request ends when none
//! but such tests is left.
//!
//! A rejection that is neither redundant nor decided stops it: before any
//! deletion nothing is written, and after a round the rounds done are
//! written and the rejection reported. The request lists, and deletes
//! none of, the statements its deletions leave unreachable [FN-11], which
//! the next judgment rejects, and each `let` its deletions leave with no
//! read.
//!
//! One judgment reads the first rejection of every function a stage rejects
//! ([`Found::further`]) and, of a module program, of every module.

use super::{
    CompilationFailure, CompilationFailureKind, CompilationStage, CompilerLimits, FormatGrammar,
};
use super::{
    ModuleCheck, canonical_format, canonical_syntax, check, module_syntax, with_library_records,
};
use crate::resolution::{DeclarationRole, ResolvedTarget};
use crate::semantic::kernel::redundancy::{Deletion, Repair, entry_deletion, steps_deletion};
use crate::semantic::{DerivedDisposition, SemanticIssue, SemanticIssueKind, SemanticLocation};
use crate::syntax::NodeId;
use crate::syntax::grammar::Production;
use crate::syntax::kept_branch::{self, Bound, Left};
use crate::syntax::views::{ConditionalAlternative, SyntaxView, SyntaxViewFailure};
use crate::{
    CanonicalSyntaxUnit, ModuleGraph, NodePath, ResolutionOutcome, SourceBundle, SourceInput,
    SyntaxCoordinate, resolve,
};

/// The bytes `start..end` of the input whose ordinal is `source`.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Span {
    pub(crate) source: usize,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// The bytes `start..end` of the source displayed as `path`: a module's check
/// numbers its sources on its own, so a rejection names its source by path.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Site {
    path: String,
    start: usize,
    end: usize,
}

/// What the request reads of one semantic rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Found {
    /// The deletions that repair the rejection; none where its disposition is
    /// neither redundant nor decided.
    pub(super) repairs: Vec<Repair<Site>>,
    /// The rejections of other functions the same judgment found.
    pub(super) further: Vec<CompilationFailure>,
}

/// One judgment of the whole unit.
pub(crate) struct Judgment {
    /// The repair of each rejection whose disposition is redundant or
    /// decided.
    pub(crate) redundant: Vec<Repair<Span>>,
    /// A rejection that is neither, which stops the request.
    pub(crate) other: Option<CompilationFailure>,
}

/// What one request that deletes redundant source did [DIAG-3].
pub struct RedundantDeletion {
    /// Each input's bytes after the last round done: the canonical
    /// rendering of a changed source, the input's own bytes otherwise.
    pub sources: Vec<Vec<u8>>,
    /// The rounds done; none writes nothing.
    pub rounds: usize,
    /// The rejection, neither redundant nor decided, that stopped it.
    pub rejection: Option<CompilationFailure>,
    /// Each statement a deletion left unreachable, as `path: statement`.
    pub unreachable: Vec<String>,
    /// Each `let` the deletions left with no read, as `path: name`; `None`
    /// where a round's sources do not resolve as one program, so no `let`
    /// could be listed.
    pub unread: Option<Vec<String>>,
    /// Each decided test left in place, as `path: if condition`: deleting it
    /// alone would leave its kept branch no form the `let` can take [GIVE-1],
    /// would declare a name twice [TYPE-6], or would lose a call the condition
    /// makes or delay a release that does work or a join [OP-5]. The last
    /// judgment's that no other rejection stopped.
    pub undeleted: Vec<String>,
}

/// What [`apply`] did.
pub(crate) struct Applied {
    /// Each input's bytes: the canonical rendering of a changed source, the
    /// input's own bytes otherwise.
    pub(crate) sources: Vec<Vec<u8>>,
    /// Each statement a deletion left unreachable, as `path: statement`.
    pub(crate) unreachable: Vec<String>,
    /// Each decided test, which no deletion alone resolves [OP-5], as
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

/// Runs the request over the sources of one source bundle [DIAG-3].
///
/// # Errors
///
/// As [`delete_redundant`].
pub fn delete_redundant_sources(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
) -> Result<RedundantDeletion, CompilationFailure> {
    delete_redundant(inputs, limits, &mut |current| {
        judgment(current, check(current, limits).err())
    })
}

/// Runs the request over the records of a module program [DIAG-3], judging
/// every module of the program's own package and of the packages it binds.
///
/// # Errors
///
/// As [`delete_redundant`].
pub fn delete_redundant_in_program(
    graph: &ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
) -> Result<RedundantDeletion, CompilationFailure> {
    delete_redundant(inputs, limits, &mut |current| {
        judgment(current, module_failures(graph, current, limits))
    })
}

/// The failure of each module's own check, in module order, or the syntax
/// failure that comes before them all [MOD-8].
fn module_failures(
    graph: &ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
) -> Vec<CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let checks = graph
        .program_modules()
        .map(|module| ModuleCheck::new(graph, inputs, module, false))
        .collect::<Vec<_>>();
    let prepared = match module_syntax::prepare(graph, inputs, &checks, limits, None) {
        Ok(prepared) => prepared,
        Err(failure) => return vec![failure],
    };
    let work = checks
        .iter()
        .zip(prepared.into_iter().map(std::sync::Mutex::new))
        .collect::<Vec<_>>();
    crate::in_parallel(&work, |(check, prepared)| {
        let prepared = prepared
            .lock()
            .expect("one owner per prepared module")
            .take();
        let entries = super::entry_signatures::named_entries(graph, check.target);
        super::entry_signatures::judge(graph, check, &entries, limits, None)
            .and_then(|()| check.run_using(graph, limits, None, prepared))
            .err()
    })
    .into_iter()
    .flatten()
    .collect()
}

/// The judgment `failures` make of `inputs`: the first of them that no
/// deletion in `inputs` repairs, or else every deletion. A dependency's
/// interface is judged by each module that reads it, so one rejection may
/// come several times.
pub(crate) fn judgment(
    inputs: &[SourceInput<'_>],
    failures: impl IntoIterator<Item = CompilationFailure>,
) -> Judgment {
    let span = |site: Site| {
        let source = inputs
            .iter()
            .position(|input| input.display_path() == site.path)?;
        Some(Span {
            source,
            start: site.start,
            end: site.end,
        })
    };
    let mut redundant = Vec::new();
    for failure in failures {
        let further = failure
            .redundant
            .as_ref()
            .map_or(&[][..], |found| found.further.as_slice());
        for rejection in std::iter::once(&failure).chain(further) {
            let repairs = rejection
                .redundant
                .iter()
                .flat_map(|found| &found.repairs)
                .map(|repair| relocated(repair.clone(), span))
                .collect::<Option<Vec<_>>>()
                .filter(|repairs| !repairs.is_empty());
            let Some(repairs) = repairs else {
                return Judgment {
                    redundant: Vec::new(),
                    other: Some(rejection.clone()),
                };
            };
            for repair in repairs {
                if !redundant.contains(&repair) {
                    redundant.push(repair);
                }
            }
        }
    }
    Judgment {
        redundant,
        other: None,
    }
}

/// `repair` with each site as `at` gives it; `None` where it gives one none.
fn relocated<S, T: Default>(repair: Repair<S>, at: impl Fn(S) -> Option<T>) -> Option<Repair<T>> {
    let mut found = true;
    let repair = repair.map(|site| {
        at(site).unwrap_or_else(|| {
            found = false;
            T::default()
        })
    });
    found.then_some(repair)
}

/// The deletions that repair `issue`, a rejection of `unit`: a decided
/// condition's test [OP-5], a redundant certificate's steps [PRF-1], a
/// covered row entry [EFF-1] or each entry no access exhibits, where none is
/// missing [EFF-2]; none for any other rejection.
pub(super) fn repairs(
    issue: &SemanticIssue,
    unit: &CanonicalSyntaxUnit,
    bundle: &SourceBundle,
) -> Vec<Repair<Site>> {
    let Ok(view) = SyntaxView::new(unit) else {
        return Vec::new();
    };
    let SemanticLocation::SourceNode(at, _) = issue.location();
    repairs_at(issue, at, &view)
        .unwrap_or_default()
        .into_iter()
        .map(|repair| {
            relocated(repair, |path: NodePath| {
                let coordinate = view.coordinate(view.node_with_path(&path)?).ok()?;
                Some(Site {
                    path: bundle.file(coordinate.source())?.display_path().to_owned(),
                    start: usize::try_from(coordinate.start().value()).ok()?,
                    end: usize::try_from(coordinate.end().value()).ok()?,
                })
            })
        })
        .collect::<Option<Vec<_>>>()
        .unwrap_or_default()
}

/// [`repairs`] of a rejection at the node `at`, by the paths of their sites.
fn repairs_at(
    issue: &SemanticIssue,
    at: &NodePath,
    view: &SyntaxView<'_>,
) -> Option<Vec<Repair<NodePath>>> {
    Some(match &issue.kind {
        SemanticIssueKind::RedundantCondition { repairs, .. } => repairs.clone(),
        SemanticIssueKind::RejectedCertificate {
            disposition: Some(DerivedDisposition::Redundant),
            ..
        } => {
            let mut node = view.node_with_path(at)?;
            while !matches!(
                view.production(node).ok()?,
                Production::InvariantStmt | Production::ApartClause
            ) {
                node = view.parent(node).ok()??;
            }
            vec![steps_deletion(view.path(node).ok()?.clone())]
        }
        SemanticIssueKind::SubsumedEffectEntry { covering, .. } => {
            vec![entry_deletion(at.clone(), Some(covering.clone())).repair]
        }
        SemanticIssueKind::EffectMismatch { missing, extra, .. } if missing.is_empty() => {
            let row = view.node_with_path(at)?;
            let mut found = Vec::new();
            for entry in view.children(row).ok()? {
                if view.production(*entry).ok()? == Production::Effect
                    && extra.contains(&view.source_spelling(*entry).ok()?)
                {
                    found.push(entry_deletion(view.path(*entry).ok()?.clone(), None).repair);
                }
            }
            found
        }
        _ => Vec::new(),
    })
}

/// Runs the request over `inputs`, with `judge` judging the whole unit
/// before each round [DIAG-3].
///
/// It ends when no redundant rejection remains, with each decided test
/// listed, whose rejection remains.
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
) -> Result<RedundantDeletion, CompilationFailure> {
    let mut outcome = RedundantDeletion {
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
        outcome.undeleted.clear();
        if judgment.redundant.is_empty() {
            return Ok(outcome);
        }
        let applied = apply(&current, &judgment.redundant, Carried::Deletion, limits)?;
        outcome.undeleted = applied.undeleted;
        let next = applied.sources;
        if next == outcome.sources {
            if outcome.undeleted.is_empty() {
                return Err(defect(
                    "a round of the redundant deletion request deleted nothing",
                ));
            }
            return Ok(outcome);
        }
        outcome.unread = match (
            outcome.unread,
            left_unread(&current, &applied.removed, limits),
        ) {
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

/// A syntax view a canonical source cannot give.
fn shape(_: SyntaxViewFailure) -> CompilationFailure {
    defect("a source's syntax has no such shape")
}

fn defect(message: &str) -> CompilationFailure {
    CompilationFailure::new(
        CompilationStage::CanonicalSource,
        CompilationFailureKind::Compiler,
        message,
    )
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
/// `path: statement`. Of the repairs of which a round carries out one, the
/// first that deletes is made. No two deletions of a round make a name compete
/// that neither does alone: a name one moves out of its block meets every
/// later declaration as `inputs` has it, the ones other tests hold included. Of two deletions that overlap, the earlier is made and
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
    let sources = Sources {
        inputs,
        views: &views,
    };
    let mut carried_one = false;
    for repair in repairs {
        if repair.one_a_round && carried_one {
            continue;
        }
        // [OP-5] a decided condition, for any of its reasons, is left.
        let decided = match &repair.deletion {
            Deletion::RemoveTest { link, keep } | Deletion::ResolveValueIf { link, keep } => {
                let left = sources.left(*link, *keep, &repair.then_unreachable)?;
                repair.is_decided(&left)
            }
            Deletion::RemoveUseBlock { .. } | Deletion::RemoveRowEntry { .. } => false,
        };
        let deletion = if decided {
            None
        } else {
            sources.deletion(&repair.deletion)?
        };
        let Some(deletion) = deletion else {
            if let Deletion::RemoveTest { link, .. } | Deletion::ResolveValueIf { link, .. } =
                &repair.deletion
            {
                let node = sources.at(*link, &[Production::IfStmt, Production::ValueIf])?;
                let bytes = sources.bytes(link.source, node)?;
                let test = bytes
                    .split(|byte| *byte == b'{')
                    .next()
                    .unwrap_or_default()
                    .trim_ascii();
                undeleted.push(format!(
                    "{}: {}",
                    inputs[link.source].display_path(),
                    String::from_utf8_lossy(test)
                ));
            }
            continue;
        };
        carried_one |= repair.one_a_round;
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
                edits[statement.source].push(Edit::whole(
                    statement.start,
                    statement.end,
                    Vec::new(),
                ));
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
            removed.extend(
                edit.removed
                    .iter()
                    .map(|&(start, end)| Span { source, start, end }),
            );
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
fn chained(
    input: &SourceInput<'_>,
    bytes: Vec<u8>,
    limits: CompilerLimits,
) -> Result<Vec<u8>, CompilationFailure> {
    let rendered = |bytes: &[u8]| -> Result<Vec<u8>, CompilationFailure> {
        let formatted =
            canonical_format(&[input.with_bytes(bytes)], FormatGrammar::Program, limits)?;
        let [source] = <[crate::RenderedSource; 1]>::try_from(formatted)
            .map_err(|_| defect("one source renders as one source"))?;
        Ok(source.bytes)
    };
    let mut bytes = rendered(&bytes)?;
    loop {
        let edit = {
            let inputs = [input.with_bytes(&bytes)];
            let bundle = SourceBundle::with_limits(&inputs, limits.source)
                .map_err(CompilationFailure::source_envelope)?;
            let unit = canonical_syntax(&bundle, limits, false)?;
            let view =
                SyntaxView::new(&unit).map_err(|_| defect("a source's syntax has no view"))?;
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
        Ok((
            offset(coordinate.start().value())?,
            offset(coordinate.end().value())?,
        ))
    }

    fn production(&self, source: usize, node: NodeId) -> Result<Production, CompilationFailure> {
        self.views[source]
            .production(node)
            .map_err(|_| defect("a node has no production"))
    }

    fn parent(&self, source: usize, node: NodeId) -> Result<Option<NodeId>, CompilationFailure> {
        self.views[source]
            .parent(node)
            .map_err(|_| defect("a node has no parent"))
    }

    /// Every node of a source, parents first.
    fn nodes(&self, source: usize) -> Result<Vec<NodeId>, CompilationFailure> {
        self.nodes_under(source, self.views[source].root())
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

    fn nodes_under(&self, source: usize, node: NodeId) -> Result<Vec<NodeId>, CompilationFailure> {
        kept_branch::nodes_under(&self.views[source], node).map_err(shape)
    }

    /// What deleting the test of the link at `link` and keeping its `keep`
    /// branch leaves of that branch.
    fn left(
        &self,
        link: Span,
        keep: bool,
        then_unreachable: &[Span],
    ) -> Result<Left, CompilationFailure> {
        let source = link.source;
        let node = self.at(link, &[Production::IfStmt, Production::ValueIf])?;
        let gone = |statement: NodeId| {
            self.extent(source, statement).is_ok_and(|(start, end)| {
                then_unreachable
                    .iter()
                    .any(|gone| gone.source == source && gone.start <= start && end <= gone.end)
            })
        };
        kept_branch::left(&self.views[source], node, keep, &gone).map_err(shape)
    }

    /// The statements' bytes, one per line.
    fn statements(
        &self,
        source: usize,
        statements: &[NodeId],
    ) -> Result<Vec<u8>, CompilationFailure> {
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
                    let inner = kept_branch::form_of(&self.views[source], *only).map_err(shape)?;
                    if self.production(source, inner)? != Production::IfStmt
                        || (production == Production::ValueIf
                            && !kept_branch::has_final_else(&self.views[source], inner)
                                .map_err(shape)?)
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
    /// `if` whose kept branch leaves no form the binding can take.
    fn deletion(
        &self,
        deletion: &Deletion<Span>,
    ) -> Result<Option<Vec<(usize, Edit)>>, CompilationFailure> {
        match deletion {
            Deletion::RemoveTest { link, keep } => {
                // A later link of a value `if` chain is a `value_if` [GRAM-7].
                let node = self.at(*link, &[Production::IfStmt, Production::ValueIf])?;
                Ok(self
                    .test(*link, node, *keep, false)?
                    .map(|edit| vec![(link.source, edit)]))
            }
            Deletion::ResolveValueIf { link, keep } => {
                let node = self.at(*link, &[Production::ValueIf])?;
                Ok(self
                    .test(*link, node, *keep, true)?
                    .map(|edit| vec![(link.source, edit)]))
            }
            Deletion::RemoveUseBlock { target } => {
                let node = self.at(
                    *target,
                    &[Production::InvariantStmt, Production::ApartClause],
                )?;
                let (start, end) = self.extent(target.source, node)?;
                let bytes = self.bytes(target.source, node)?;
                let open = bytes
                    .iter()
                    .position(|byte| *byte == b'{')
                    .ok_or_else(|| defect("an invariant with no certificate"))?;
                // An `apart` clause keeps its braces when it holds no step.
                let left: &[u8] =
                    if self.production(target.source, node)? == Production::ApartClause {
                        b" {}"
                    } else {
                        b";"
                    };
                Ok(Some(vec![(
                    target.source,
                    Edit::whole(
                        start + bytes[..open].trim_ascii_end().len(),
                        end,
                        left.to_vec(),
                    ),
                )]))
            }
            Deletion::RemoveRowEntry { entry } => self.row_entry(*entry).map(Some),
        }
    }

    /// The edit that deletes the test of the link `node`, keeping the branch
    /// `keep` selects; `None` where the link binds a `let` that can take no
    /// form the kept branch leaves.
    fn test(
        &self,
        site: Span,
        node: NodeId,
        keep: bool,
        value: bool,
    ) -> Result<Option<Edit>, CompilationFailure> {
        let source = site.source;
        let (start, end) = self.extent(source, node)?;
        let link = Span { source, start, end };
        let blocks = self.views[source]
            .conditional_blocks(node)
            .map_err(|_| defect("a link has no blocks"))?;
        let parent = self
            .parent(source, node)?
            .ok_or_else(|| defect("a link has no parent"))?;
        let chained = matches!(
            self.production(source, parent)?,
            Production::IfStmt | Production::ValueIf
        );
        // Every edit below carries the kept branch, or the next link, and
        // removes the rest of the link: its test and its dead branch.
        let extents = |nodes: &[NodeId]| -> Result<Vec<(usize, usize)>, CompilationFailure> {
            nodes
                .iter()
                .map(|node| self.extent(source, *node))
                .collect()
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
                    let start = before
                        .trim_ascii_end()
                        .strip_suffix(b"else")
                        .map_or(link.start, |kept| kept.trim_ascii_end().len());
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
        let statement = kept_branch::statement_of(&self.views[source], node).map_err(shape)?;
        let (start, end) = self.extent(source, statement)?;
        if !value {
            return Ok(Some(edit(
                start,
                end,
                self.statements(source, &kept)?,
                carried,
            )));
        }
        // A value `if` binds a `let` [GIVE-1]: the kept statements before
        // the first that delivers go before the binding, which takes what
        // delivers. A branch none of whose statements delivers never reaches
        // the binding's continuation, and its statements take the `let`'s
        // place.
        let Some(first) =
            kept_branch::first_delivering(&self.views[source], &kept).map_err(shape)?
        else {
            return Ok(Some(edit(
                start,
                end,
                self.statements(source, &kept)?,
                carried,
            )));
        };
        let Some(bound) = kept_branch::binds(&self.views[source], &kept[first..]).map_err(shape)?
        else {
            return Ok(None);
        };
        let mut text = self.statements(source, &kept[..first])?;
        text.extend_from_slice(&self.inputs[source].bytes()[start..link.start]);
        text.extend(self.initializer(source, bound)?);
        // The initializer carries every kept statement from the first that
        // delivers on, a lone `give` without its keyword, which no use reads.
        Ok(Some(edit(start, end, text, carried)))
    }

    /// The source of what a `let` binds for `bound`.
    fn initializer(&self, source: usize, bound: Bound) -> Result<Vec<u8>, CompilationFailure> {
        match bound {
            Bound::Give(give) => {
                let datum = self
                    .bytes(source, give)?
                    .strip_prefix(b"give")
                    .and_then(|rest| rest.trim_ascii().strip_suffix(b";"))
                    .ok_or_else(|| defect("a delivery is not a `give`"))?;
                let mut text = datum.trim_ascii().to_vec();
                text.push(b';');
                Ok(text)
            }
            Bound::Form(form) => Ok(self.bytes(source, form)?.to_vec()),
        }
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
                if !self.module_level(source, signature)?
                    || self.signature_name(source, signature)? != name
                {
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

    /// The edit that deletes one entry with its separator, or writes `pure`
    /// for the row's last entry.
    fn entry_edit(&self, source: usize, entry: NodeId) -> Result<Edit, CompilationFailure> {
        let row = self
            .parent(source, entry)?
            .ok_or_else(|| defect("an entry stands in no row"))?;
        let entries = self.views[source]
            .children(row)
            .map_err(|_| defect("a row has no entries"))?
            .iter()
            .copied()
            .filter(|child| {
                self.production(source, *child)
                    .is_ok_and(|production| production == Production::Effect)
            })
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
            None => Edit::whole(
                self.extent(source, entries[position - 1])?.1,
                end,
                Vec::new(),
            ),
        })
    }

    /// The innermost function declaration or signature that holds `node`.
    fn function_of(&self, source: usize, node: NodeId) -> Result<NodeId, CompilationFailure> {
        let mut current = node;
        while !matches!(
            self.production(source, current)?,
            Production::FnDecl | Production::FnSig
        ) {
            current = self
                .parent(source, current)?
                .ok_or_else(|| defect("an entry stands in no signature"))?;
        }
        Ok(current)
    }

    fn signature_name(
        &self,
        source: usize,
        signature: NodeId,
    ) -> Result<Vec<u8>, CompilationFailure> {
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
fn left_unread(
    inputs: &[SourceInput<'_>],
    removed: &[Span],
    limits: CompilerLimits,
) -> Option<Vec<String>> {
    let bundle = SourceBundle::with_prelude(inputs, limits.source).ok()?;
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
        if declaration.role() != DeclarationRole::Let
            || reads.get(&declaration.id()) != Some(&(false, true))
        {
            continue;
        }
        let at = span(declaration.origin().coordinate())?;
        let Some(input) = inputs.get(at.source) else {
            continue;
        };
        if !gone(at) {
            unread.push(format!(
                "{}: {}",
                input.display_path(),
                declaration.spelling()
            ));
        }
    }
    Some(unread)
}
