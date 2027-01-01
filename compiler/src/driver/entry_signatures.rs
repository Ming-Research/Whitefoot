//! Signature closure is relative to an invocation. Only successful checks
//! may also supply an ordinary module acceptance.

use super::{
    BuildCache, CheckOutcome, CompilationFailure, CompilerLimits, EntryRequest, MODULE_VERDICTS,
    ModuleCheck, Selection, SourceInput, content_digest, decode_outcome, encode_outcome,
    module_syntax, record_acceptances, validated_acceptance,
};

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
        let entries: Vec<_> = match selection {
            Some(selected) => std::iter::once(selected.request())
                .filter(|entry| entry.module == check.target)
                .collect(),
            None => named_entries(graph, check.target),
        };
        let reading = content_digest(&check.reading);
        let signature_key = cache.filter(|_| !entries.is_empty()).map(|_| {
            let mut key = check.material.clone();
            for entry in &entries {
                key.extend_from_slice(
                    format!("\nentry {} {}\n", entry.public, entry.name).as_bytes(),
                );
            }
            key
        });
        if let Some((cache, key)) = cache.zip(signature_key.as_ref()) {
            if limits == CompilerLimits::default()
                && cache.load("entry-signatures", key).as_deref() == Some(b"accepted")
            {
                continue;
            }
        } else {
            if validated_acceptance(graph, inputs, check, limits, cache)?.is_some() {
                continue;
            }
            let recorded = cache
                .and_then(|cache| cache.load(MODULE_VERDICTS, &check.material))
                .and_then(|payload| decode_outcome(&payload, &reading));
            if matches!(recorded, Some(CheckOutcome::Accepted { .. })) {
                continue;
            }
        }
        // A rejection is left to a module check, which records it with its
        // impact report; a build needs only its first failure.
        let judged = check.run_using(graph, limits, cache, canonical, &entries)?;
        if let Some(cache) = cache {
            if let Some(key) = signature_key
                && limits == CompilerLimits::default()
            {
                let _ = cache.store("entry-signatures", &key, b"accepted");
            }
            record_acceptances(graph, inputs, check, &judged, limits, cache);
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
