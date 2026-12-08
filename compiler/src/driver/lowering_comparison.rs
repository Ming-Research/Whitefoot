//! The builds that report how the rewrites from the analysis phase compare
//! with today's lowering, function by function, for `whitefootc
//! --lowering-comparison` (#526). They go with the comparison once the
//! rewrites generate the code (#527).

use super::{
    CompilationFailure, CompilerLimits, LlvmModule, ModuleEntry, SourceInput,
    build_module_entry_reporting, compile_reporting,
};

/// Compiles a source bundle as [`super::compile_with_permission_ledger`]
/// does, and reports, one line for each function and a line of totals, how
/// the rewrites compared with the lowering that gave the module. A compiler
/// without debug assertions compares nothing and reports no line.
///
/// # Errors
/// Returns the same compilation failures as [`super::compile_with_overlap`].
pub fn compile_with_lowering_comparison(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<(LlvmModule, Vec<String>), CompilationFailure> {
    compile_reporting(inputs, limits, overlap, true)
        .map(|reported| (reported.module, reported.comparison))
}

/// Compiles a module program's entry as
/// [`super::compile_module_program_with_permission_ledger`] does, reading
/// and writing no build cache, and reports the comparison as
/// [`compile_with_lowering_comparison`] does.
///
/// # Errors
/// Returns the same compilation failures as [`super::compile_module_program`].
pub fn build_module_entry_with_lowering_comparison(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<(LlvmModule, Vec<String>), CompilationFailure> {
    build_module_entry_reporting(graph, inputs, entry, limits, overlap, None, false, true)
        .map(|(reported, _)| (reported.module, reported.comparison))
}
