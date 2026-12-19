//! `whitefootc --lowering-comparison`: builds one program as an ordinary
//! build does, with no cache, and prints how the rewrites from the analysis
//! phase compare with today's lowering, one line for each function and a
//! line of totals (#526). It links and writes nothing. It goes with the
//! comparison once the rewrites generate the code (#527).

use whitefoot::{
    CompilerLimits, SourceInput, build_module_entry_with_lowering_comparison,
    compile_with_lowering_comparison, prepare_toolchain,
};

use super::{Options, Stop, module_inputs, read_module_program, selected_entry, source_names};

const OPTION: &str = "--lowering-comparison";

/// The other arguments, when `arguments` ask for the comparison.
pub(super) fn requested(arguments: &[String]) -> Option<Vec<String>> {
    arguments
        .iter()
        .any(|argument| argument == OPTION)
        .then(|| {
            arguments
                .iter()
                .filter(|argument| *argument != OPTION)
                .cloned()
                .collect()
        })
}

/// Builds the program `arguments` name and prints the comparison.
pub(super) fn run(arguments: &[String]) -> Result<(), Stop> {
    if !cfg!(debug_assertions) {
        return Err(Stop::invocation(format!(
            "{OPTION} needs a compiler built with debug assertions, which alone compares"
        )));
    }
    let options = Options::parse(arguments).map_err(Stop::invocation)?;
    let others = [
        (options.emit_llvm, "--emit-llvm"),
        (options.output.is_some(), "-o"),
        (options.check, "--check"),
        (options.format, "--format"),
        (options.par_ledger, "--par-ledger"),
        (options.stack_ledger, "--stack-ledger"),
        (options.dispatch_ledger, "--dispatch-ledger"),
        (options.lock_ledger, "--lock-ledger"),
        (options.check_modules, "--check-modules"),
        (
            options.check_module.is_some(),
            "--check-module/--check-interface",
        ),
        (
            options.render_interface.is_some(),
            "--render-interface/--compare-interface",
        ),
        (options.report, "--report"),
        (options.cache.is_some(), "--cache"),
        (options.fragments.is_some(), "--fragments"),
        (options.full_lto, "--full-lto"),
        (options.sanitize.is_some(), "--sanitize"),
    ];
    if let Some((_, other)) = others.iter().find(|(present, _)| *present) {
        return Err(Stop::invocation(format!(
            "{OPTION} prints a comparison and builds nothing else: write no {other}"
        )));
    }
    let limits = CompilerLimits::default();
    prepare_toolchain().map_err(Stop::toolchain)?;
    let (_, lines) = if let Some(graph) = &options.graph {
        let (graph, sources) = read_module_program(graph)?;
        let inputs = module_inputs(&sources);
        let entry = selected_entry(&options)?.ok_or_else(|| {
            Stop::invocation(format!(
                "{OPTION} builds an entry: write --entry NAME or --function pkg::module::name"
            ))
        })?;
        build_module_entry_with_lowering_comparison(
            &graph,
            &inputs,
            entry,
            limits,
            options.overlap(),
        )
    } else {
        let mut paths = Vec::with_capacity(options.sources.len());
        let mut bytes = Vec::with_capacity(options.sources.len());
        for (index, source) in options.sources.iter().enumerate() {
            bytes.push(std::fs::read(source).map_err(|error| {
                Stop::invocation(format!("cannot read {}: {error}", source.display()))
            })?);
            paths.push(source_names(source, index));
        }
        let inputs: Vec<_> = paths
            .iter()
            .zip(&bytes)
            .map(|((logical, display), bytes)| SourceInput::from_host_path(logical, display, bytes))
            .collect();
        compile_with_lowering_comparison(&inputs, limits, options.overlap())
    }
    .map_err(Stop::Compilation)?;
    for line in &lines {
        println!("{line}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{requested, run};

    fn arguments(written: &[&str]) -> Vec<String> {
        written.iter().map(|argument| (*argument).to_owned()).collect()
    }

    #[test]
    fn the_option_is_taken_out_of_the_arguments_it_is_written_among() {
        assert_eq!(requested(&arguments(&["--par", "value.wf"])), None);
        assert_eq!(
            requested(&arguments(&["--par", "--lowering-comparison", "value.wf"])),
            Some(arguments(&["--par", "value.wf"]))
        );
    }

    #[test]
    fn a_comparison_builds_nothing_else() {
        for other in [&["--emit-llvm"][..], &["--check"], &["-o", "out"], &["--par-ledger"]] {
            let mut written = other.to_vec();
            written.push("value.wf");
            let Err(super::Stop::Driver { message, .. }) = run(&arguments(&written)) else {
                panic!("{other:?} is refused");
            };
            assert!(message.contains(&format!("write no {}", other[0])), "{message}");
        }
    }
}
