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
        let entries = signature_requests(graph, check.target, selection);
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
