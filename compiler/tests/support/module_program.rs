//! The one path from a module program's directory to its source verdict or its
//! compiled entry, for the tests that read a program from disk: the
//! conformance adapter's module-form cases and the module programs of the
//! documentation examples.
//!
//! The directory holds a `modules.wfg` and one directory per registered module
//! [MOD-1, MOD-2]. A program that cannot be formed or read is an input failure
//! of the invocation, which is no source-language rejection [MOD-2, MOD-11].

use std::path::Path;

use whitefoot::{
    CompilationFailure, CompilerLimits, LlvmModule, ModuleEntry, ModuleGraph, ModuleProgramFailure,
    ModuleSourceFile, OverlapLowering, SourceInput, check_module_entry, check_module_program,
    compile_module_program, discover_module_sources, form_module_program_graph,
};

/// Why a module program directory gives no verdict.
pub(crate) enum LoadFailure {
    /// A graph record of the program is rejected: a source-language verdict.
    Source(CompilationFailure),
    /// A directory or record cannot be read: the invocation's input is not in
    /// the shape [MOD-2] requires.
    Input(String),
}

/// A module program's graph and the records its graph registers.
pub(crate) struct LoadedProgram {
    graph: ModuleGraph,
    sources: Vec<ModuleSourceFile>,
}

/// Forms the graph at `root/modules.wfg` and reads every record it registers.
pub(crate) fn load(root: &Path, limits: CompilerLimits) -> Result<LoadedProgram, LoadFailure> {
    let graph = match form_module_program_graph(&root.join("modules.wfg"), limits) {
        Ok(graph) => graph,
        Err(ModuleProgramFailure::Compilation(failure)) => {
            return Err(LoadFailure::Source(failure));
        }
        Err(ModuleProgramFailure::Discovery(failure)) => {
            return Err(LoadFailure::Input(failure.to_string()));
        }
    };
    let sources = discover_module_sources(root, &graph)
        .map_err(|failure| LoadFailure::Input(failure.to_string()))?;
    Ok(LoadedProgram { graph, sources })
}

impl LoadedProgram {
    fn inputs(&self) -> Vec<SourceInput<'_>> {
        self.sources
            .iter()
            .map(|source| {
                SourceInput::new(&source.logical_path, &source.bytes)
                    .in_module(source.module, source.role)
            })
            .collect()
    }

    /// The source verdict of every module and the composition of every named
    /// entry [MOD-8, MOD-9].
    pub(crate) fn check(&self, limits: CompilerLimits) -> Result<(), CompilationFailure> {
        let inputs = self.inputs();
        check_module_program(&self.graph, &inputs, limits)?;
        for entry in self.graph.entries() {
            check_module_entry(
                &self.graph,
                &inputs,
                ModuleEntry::Named(entry.name()),
                limits,
            )?;
        }
        Ok(())
    }

    /// The names of the program's entries, in graph order [MOD-9].
    pub(crate) fn entries(&self) -> impl Iterator<Item = &str> {
        self.graph.entries().iter().map(|entry| entry.name())
    }

    /// The compiled module of the entry named `entry`.
    pub(crate) fn compile(
        &self,
        entry: &str,
        limits: CompilerLimits,
        overlap: OverlapLowering,
    ) -> Result<LlvmModule, CompilationFailure> {
        compile_module_program(
            &self.graph,
            &self.inputs(),
            ModuleEntry::Named(entry),
            limits,
            overlap,
        )
    }
}
