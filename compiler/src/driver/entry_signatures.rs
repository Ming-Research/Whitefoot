//! The signatures of entries are relative to the graph and the invocation,
//! and a module's own verdict is not. So the two are recorded apart, and
//! adding or selecting an entry of a module already checked judges only its
//! signature.

use super::{
    BuildCache, CheckOutcome, CompilationFailure, CompilerLimits, EntryRequest, MODULE_VERDICTS,
    ModuleCheck, ResolutionOutcome, Selection, SourceInput, canonical_program, content_digest,
    decode_outcome, encode_outcome, module_syntax, record_acceptances, resolve,
    validated_acceptance,
};
use crate::semantic::EntrySignatures;

/// [MOD-8] a composition holds only while every selected module's own
/// verdict does. Each module is checked against its dependencies' interfaces
/// alone, in row order, reusing an acceptance a cache recorded for exactly
/// its inputs. DIAG-1 admits syntax across all selected records first; the
/// first subsequent rejected module's failure is the composition's.
pub(super) fn require_module_verdicts(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    modules: &[crate::ModuleId],
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
) -> Result<(), CompilationFailure> {
    require_selected_verdicts(graph, inputs, modules, limits, cache, None)
}

pub(super) fn require_selected_verdicts(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    modules: &[crate::ModuleId],
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
    selection: Option<&Selection<'_>>,
) -> Result<(), CompilationFailure> {
    let checks = modules
        .iter()
        .map(|module| ModuleCheck::new(graph, inputs, *module, false))
        .collect::<Vec<_>>();
    let prepared = module_syntax::prepare(graph, inputs, &checks, limits, cache)?;
    for (check, canonical) in checks.iter().zip(prepared) {
        let entries = signature_requests(graph, check.target, selection);
        let reading = content_digest(&check.reading);
        let held = validated_acceptance(graph, inputs, check, limits, cache)?.is_some()
            || cache
                .and_then(|cache| cache.load(MODULE_VERDICTS, &check.material))
                .and_then(|payload| decode_outcome(&payload, &reading))
                .is_some_and(|outcome| matches!(outcome, CheckOutcome::Accepted { .. }));
        if held {
            judge(graph, check, &entries, limits, cache)?;
            continue;
        }
        // A rejection is left to a module check, which records it with its
        // impact report; a build needs only its first failure.
        let judged = check.run_using(graph, limits, cache, canonical, &entries)?;
        if let Some(cache) = cache {
            record_acceptances(graph, inputs, check, &judged, limits, cache);
            record(check, &entries, limits, cache);
            let pending = judged
                .first()
                .map(|judged| judged.pending.clone())
                .unwrap_or_default();
            // A failed publication costs only a later recomputation.
            let _ = cache.store(
                MODULE_VERDICTS,
                &check.material,
                &encode_outcome(&CheckOutcome::Accepted { pending }, &reading),
            );
        }
    }
    Ok(())
}

/// The cache family of modules whose entries' signatures fit.
pub(super) const ENTRY_SIGNATURES: &str = "entry-signatures";

/// What the signature judgment of a module's entries depends on: the
/// records its check reads and which functions are its entries.
pub(super) fn signature_material(
    check: &ModuleCheck<'_>,
    entries: &[EntryRequest<'_>],
    limits: CompilerLimits,
) -> Vec<u8> {
    let mut material = format!("entry-signatures 1\nlimits {limits:?}\n").into_bytes();
    for entry in entries {
        material.extend_from_slice(format!("entry {} {}\n", entry.public, entry.name).as_bytes());
    }
    material.extend_from_slice(&check.material);
    material
}

/// Records that the signatures of a module's entries fit.
pub(super) fn record(
    check: &ModuleCheck<'_>,
    entries: &[EntryRequest<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) {
    if !entries.is_empty() {
        // A failed publication costs only a later recomputation.
        let _ = cache.store(
            ENTRY_SIGNATURES,
            &signature_material(check, entries, limits),
            b"fit",
        );
    }
}

/// Whether a module check that also judged `entries` failed at one of their
/// signatures: no judgment of the module itself cites PROG-3.
pub(super) fn misfit(entries: &[EntryRequest<'_>], failure: &CompilationFailure) -> bool {
    !entries.is_empty() && failure.rule_id() == Some("PROG-3")
}

/// [PROG-3] judges the signatures of the entries of a module whose own
/// verdict is held, or reuses the answer recorded for the same records and
/// entries. It checks no function body. A module without a held verdict has
/// them judged within its check instead. Signature closure precedes every
/// judgment of a body [DIAG-4], so this failure comes before a held
/// rejection of a later stage; a fault of an earlier stage is no answer here
/// and is left to the held verdict.
pub(super) fn judge(
    graph: &crate::ModuleGraph,
    check: &ModuleCheck<'_>,
    entries: &[EntryRequest<'_>],
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
) -> Result<(), CompilationFailure> {
    if entries.is_empty() {
        return Ok(());
    }
    if let Some(cache) = cache
        && cache
            .load(
                ENTRY_SIGNATURES,
                &signature_material(check, entries, limits),
            )
            .as_deref()
            == Some(b"fit".as_slice())
    {
        return Ok(());
    }
    let canonical = canonical_program(&check.selected, Some(graph.modules()), limits)?;
    let bundle = canonical.classified_bundle().source_bundle().clone();
    let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
        return Ok(());
    };
    let scope = crate::VerdictScope::Module(check.target);
    match crate::semantic::judge_entry_signatures(&resolved, scope, entries) {
        EntrySignatures::Fit => {
            if let Some(cache) = cache {
                record(check, entries, limits, cache);
            }
            Ok(())
        }
        EntrySignatures::Unfit(issue) => {
            Err(CompilationFailure::semantic(&issue, &resolved, &bundle))
        }
        EntrySignatures::Unjudged => Ok(()),
    }
}

/// [MOD-9] Every named entry declared in a checked module must fit,
/// even when the invocation selects another function. Only an unnamed
/// selection adds a request. Heap requirements stay with admit_entry.
pub(super) fn signature_requests<'a>(
    graph: &'a crate::ModuleGraph,
    target: crate::ModuleId,
    selection: Option<&Selection<'a>>,
) -> Vec<EntryRequest<'a>> {
    let mut entries = named_entries(graph, target);
    if let Some(selected) = selection
        && !selected.public
        && selected.module == target
    {
        entries.push(selected.request());
    }
    entries
}

/// Composition verdicts and emitted modules depend on which functions
/// have to fit PROG-3. Entry labels and sibling heap requirements have
/// no bearing on that judgment or on reusable module verdicts.
pub(super) fn push_composition(
    material: &mut Vec<u8>,
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    modules: &[crate::ModuleId],
) {
    super::push_selection(material, graph, selection);
    super::push_graph_facts(material, graph, modules);
    for entry in graph.entries() {
        if modules.contains(&entry.module()) {
            super::push_module_line(material, "signature-module", graph, entry.module());
            material.extend_from_slice(format!("signature {}\n", entry.function()).as_bytes());
        }
    }
}

pub(super) fn named_entries(
    graph: &crate::ModuleGraph,
    target: crate::ModuleId,
) -> Vec<EntryRequest<'_>> {
    graph
        .entries()
        .iter()
        .filter(|entry| entry.module() == target)
        .map(|entry| EntryRequest {
            module: entry.module(),
            name: entry.function(),
            public: true,
            no_heap: entry.no_heap(),
        })
        .collect()
}
