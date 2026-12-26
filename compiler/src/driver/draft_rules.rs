//! The front end under a named rule set [`RuleSet`]: the draft's rules run
//! beside the active ones, which alone are the acceptance path. The two may
//! share a build cache: the key of every verdict and receipt holds the rule
//! set it was judged under [MOD-8].

use super::{
    BuildCache, CheckVerdict, CompilationFailure, CompilerLimits, ModuleCheck, ModuleEntry, admit_entry,
    composition_inputs, entry_selection, module_check_inputs, module_verdict_using, registered_module,
    require_module_verdicts,
    with_checked_program_using, with_library_records_under,
};
use crate::{RuleSet, SourceInput, VerdictScope};

/// The rules one front-end run judges under and the cache, when one is
/// given, whose verdicts and proof receipts it reuses and records.
#[derive(Clone, Copy)]
pub(super) enum FrontEnd<'cache> {
    Active(Option<&'cache BuildCache>),
    Draft(Option<&'cache BuildCache>),
}

impl<'cache> FrontEnd<'cache> {
    /// The run's rules with no cache.
    pub(super) const fn under(rule_set: RuleSet) -> Self {
        Self::using(rule_set, None)
    }

    /// The run's rules with the cache it reads and records.
    const fn using(rule_set: RuleSet, cache: Option<&'cache BuildCache>) -> Self {
        match rule_set {
            RuleSet::Active => Self::Active(cache),
            RuleSet::Draft => Self::Draft(cache),
        }
    }

    /// The cache whose proof receipts the run reuses and records.
    pub(super) const fn cache(self) -> Option<&'cache BuildCache> {
        match self {
            Self::Active(cache) | Self::Draft(cache) => cache,
        }
    }

    /// The rules the run forms and judges its unit under.
    pub(super) const fn rule_set(self) -> RuleSet {
        match self {
            Self::Active(_) => RuleSet::Active,
            Self::Draft(_) => RuleSet::Draft,
        }
    }
}

/// [`super::module_verdict`] of `module`, or of its interface alone, by the
/// rules and the cache of `front`.
pub(super) fn module_verdict_under(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    (module, interface_only): (&str, bool),
    limits: CompilerLimits,
    front: FrontEnd<'_>,
) -> Result<CheckVerdict, CompilationFailure> {
    let inputs = &with_library_records_under(graph, inputs, front.rule_set());
    let target = registered_module(graph, module)?;
    let check = ModuleCheck::new(front.rule_set(), graph, inputs, target, interface_only);
    module_verdict_using(graph, inputs, module, &check, limits, front, None)
}

/// [`super::check`] under `rule_set`, with no cache.
///
/// # Errors
///
/// Returns the check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_under(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<(), CompilationFailure> {
    check_using(inputs, limits, rule_set, None)
}

/// [`check_under`], reusing and recording the proof receipts of `cache`.
///
/// # Errors
///
/// Returns the check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_using(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    rule_set: RuleSet,
    cache: Option<&BuildCache>,
) -> Result<(), CompilationFailure> {
    with_checked_program_using(
        inputs,
        None,
        limits,
        FrontEnd::using(rule_set, cache),
        VerdictScope::Bundle,
        |_, _| Ok(()),
    )
}

/// [`super::check_module`] of `module`, or of its interface alone, under
/// `rule_set`, with no cache.
///
/// # Errors
///
/// Returns the module check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_module_under(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    (module, interface_only): (&str, bool),
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<(), CompilationFailure> {
    let inputs = &with_library_records_under(graph, inputs, rule_set);
    let target = registered_module(graph, module)?;
    let selected = module_check_inputs(graph, inputs, target, interface_only);
    with_checked_program_using(
        &selected,
        Some(graph.modules()),
        limits,
        FrontEnd::under(rule_set),
        VerdictScope::Module(target),
        |_, _| Ok(()),
    )
}

/// [`super::check_module_program`] under `rule_set`, with no cache.
///
/// # Errors
///
/// Returns the program check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_module_program_under(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<(), CompilationFailure> {
    check_module_program_using(graph, inputs, limits, rule_set, None)
}

/// [`check_module_program_under`], reusing and recording the verdicts and the
/// proof receipts of `cache`.
///
/// # Errors
///
/// Returns the program check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_module_program_using(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    rule_set: RuleSet,
    cache: Option<&BuildCache>,
) -> Result<(), CompilationFailure> {
    let inputs = &with_library_records_under(graph, inputs, rule_set);
    let modules = graph.program_modules().collect::<Vec<_>>();
    require_module_verdicts(graph, inputs, &modules, limits, FrontEnd::using(rule_set, cache))
}

/// [`super::check_module_entry`] under `rule_set`, with no cache.
///
/// # Errors
///
/// Returns the entry check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_module_entry_under(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<(), CompilationFailure> {
    check_module_entry_using(graph, inputs, entry, limits, rule_set, None)
}

/// [`check_module_entry_under`], reusing and recording the verdicts and the
/// proof receipts of `cache`.
///
/// # Errors
///
/// Returns the entry check's failure under `rule_set`.
#[doc(hidden)]
pub fn check_module_entry_using(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    rule_set: RuleSet,
    cache: Option<&BuildCache>,
) -> Result<(), CompilationFailure> {
    let front = FrontEnd::using(rule_set, cache);
    let inputs = &with_library_records_under(graph, inputs, rule_set);
    let selection = entry_selection(graph, entry)?;
    let (modules, selected) = composition_inputs(graph, inputs, selection.module);
    require_module_verdicts(graph, inputs, &modules, limits, front)?;
    with_checked_program_using(
        &selected,
        Some(graph.modules()),
        limits,
        front,
        VerdictScope::Composition,
        |checked, resolved| admit_entry(&checked, resolved, &selection),
    )
}

/// Observe the entry's composition once for the wait-restoration trial.
/// The driver records the ordinary entry verdict independently, including
/// its separate module checks.
#[cfg(test)]
pub(super) fn record_wait_restoration_entry(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<(), CompilationFailure> {
    let selection = entry_selection(graph, entry)?;
    let inputs = &with_library_records_under(graph, inputs, rule_set);
    let (_, selected) = composition_inputs(graph, inputs, selection.module);
    with_checked_program_using(
        &selected,
        Some(graph.modules()),
        limits,
        FrontEnd::under(rule_set),
        VerdictScope::Composition,
        |checked, resolved| admit_entry(&checked, resolved, &selection),
    )
}

/// [`super::compile`] under `rule_set`, with no cache: the module a source
/// bundle's `main` lowers to, sequentially.
#[cfg(test)]
pub(crate) fn compile_under(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    rule_set: RuleSet,
) -> Result<crate::LlvmModule, CompilationFailure> {
    compile_with_overlap_under(inputs, limits, crate::OverlapLowering::Off, rule_set)
}

/// [`super::compile_with_overlap`] under `rule_set`, with no cache.
///
/// # Errors
///
/// Returns the compilation's failure under `rule_set`.
#[doc(hidden)]
pub fn compile_with_overlap_under(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    rule_set: RuleSet,
) -> Result<crate::LlvmModule, CompilationFailure> {
    super::compile_selected(
        inputs,
        None,
        limits,
        overlap,
        &super::Selection {
            module: crate::ModuleId::BUNDLE_ROOT,
            name: "main",
            no_heap: false,
            public: false,
            written: None,
            fragments: false,
        },
        FrontEnd::under(rule_set),
    )
    .map(|reported| reported.module)
}

#[cfg(test)]
mod tests;
