//! Locates and renders the rejections of a module program's entries that
//! belong to no module's own verdict [MOD-8, MOD-9, STOR-8].

use super::{
    Anchor, CompilationFailure, CompilationFailureKind, CompilationStage, EntryRequest,
    EntrySource, ResolvedSyntaxUnit, Selection, SourceBundle,
};
use crate::{CheckedProgram, EntryFunctionIssue, EntryRejection};

/// Why an entry is rejected beyond the verdicts of its modules and its own
/// signature [MOD-8, MOD-9, STOR-8].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CompositionIssue {
    /// An interface declares this function and no implementation record of
    /// its module defines it yet: the module checks, but no entry composes
    /// until the definition exists [MOD-8].
    PendingDeclaration { declaration: String },
    /// The entry names no function of its module [MOD-9].
    EntryFunctionMissing { function: String },
    /// A named entry runs a public function, and this one is private to its
    /// module [MOD-9].
    EntryFunctionPrivate { function: String },
    /// A named entry runs a nongeneric function, and this one is generic
    /// [MOD-9].
    EntryFunctionGeneric { function: String },
    /// The entry states `no_heap`, and its execution closure requires the
    /// heap along this call path, each function named by its module's path;
    /// the last one introduces the requirement by allocating or by holding a
    /// `Box` or runtime-capacity value [STOR-8].
    HeapInClosure { path: Vec<String> },
}

/// [MOD-9] the rejection of an entry that names no function it may run. A
/// named entry is located at its `entry_decl` in the graph record; an unnamed
/// entry is written only in the build's selection.
pub(super) fn entry_function_failure(
    entry: &EntryRequest<'_>,
    issue: EntryFunctionIssue,
    bundle: &SourceBundle,
) -> CompilationFailure {
    let function = entry.name.to_owned();
    let issue = match issue {
        EntryFunctionIssue::Missing => CompositionIssue::EntryFunctionMissing { function },
        EntryFunctionIssue::Private => CompositionIssue::EntryFunctionPrivate { function },
        EntryFunctionIssue::Generic => CompositionIssue::EntryFunctionGeneric { function },
    };
    let written = match entry.source {
        EntrySource::Graph(place) => place.cloned(),
        EntrySource::Bundle | EntrySource::Build => None,
    };
    CompilationFailure::composition(
        CompilationStage::Resolution,
        "MOD-9",
        &issue,
        bundle,
        written,
    )
}

/// Locates and renders an entry's composition rejection [MOD-8, STOR-8]; the
/// checked program makes the judgment.
pub(super) fn admit_entry(
    checked: &CheckedProgram,
    resolved: &ResolvedSyntaxUnit,
    selection: &Selection<'_>,
) -> Result<(), CompilationFailure> {
    let Err(rejection) = checked.admit_entry(resolved, selection.request()) else {
        return Ok(());
    };
    let bundle = resolved.syntax().classified_bundle().source_bundle();
    let at_declaration = |rule, issue: CompositionIssue, declaration: &crate::DeclarationRecord| {
        CompilationFailure::at_source(
            CompilationStage::Semantics,
            rule,
            &issue,
            bundle,
            declaration.origin().coordinate(),
            Anchor::Start,
        )
    };
    Err(match rejection {
        EntryRejection::PendingDeclaration(declaration) => at_declaration(
            "MOD-8",
            CompositionIssue::PendingDeclaration {
                declaration: declaration.spelling().to_owned(),
            },
            declaration,
        ),
        EntryRejection::Unchecked => CompilationFailure::new(
            CompilationStage::Semantics,
            CompilationFailureKind::Compiler,
            format!(
                "the entry function `{}` has no checked body",
                selection.name
            ),
        ),
        EntryRejection::HeapInClosure { path, introducer } => {
            // The path names each function by its module's path and its
            // source name; an instance keeps its template's name, since the
            // walk passes through it with its supplied actuals.
            let names = path
                .iter()
                .filter_map(|id| checked.data.functions.get(id.0 as usize))
                .map(|function| match bundle.module(function.module) {
                    Some(module) => format!("{}::{}", module.qualified_name(), function.name),
                    None => function.name.clone(),
                })
                .collect::<Vec<_>>();
            let issue = CompositionIssue::HeapInClosure { path: names };
            match introducer {
                Some(declaration) => at_declaration("MOD-17", issue, declaration),
                None => CompilationFailure::composition(
                    CompilationStage::Semantics,
                    "MOD-17",
                    &issue,
                    bundle,
                    None,
                ),
            }
        }
    })
}
