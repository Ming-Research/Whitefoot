//! The standard library under the draft's rules.

use crate::{CompilerLimits, RuleSet, SourceInput};

/// Every module of `lib/std` is accepted under the draft's rules: no body or
/// contract of it stops as unsupported or is rejected.
#[test]
fn the_standard_library_is_accepted() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib/std");
    let limits = CompilerLimits::default();
    let graph = crate::form_module_program_graph(&root.join("modules.wfg"), limits).expect("the graph forms");
    let sources = crate::discover_module_sources(&root, &graph).expect("its sources");
    let inputs = sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    assert!(inputs.len() > 10, "the library is read: {} files", inputs.len());
    if let Err(failure) = crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft) {
        panic!("{failure}");
    }
}
