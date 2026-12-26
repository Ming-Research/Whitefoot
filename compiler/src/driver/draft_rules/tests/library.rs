//! The standard library under the draft's rules.

use crate::{CompilerLimits, RuleSet, SourceInput};

/// Every module of `lib/std` is accepted under the draft's rules: no body or
/// contract of it stops as unsupported or is rejected. `std::snapshot` is left
/// out, since the draft's library has no such module [PRE-2]. Three host
/// functions' rows are first put in the draft's order, which is the
/// parameters' [EFF-1] and which the draft's own records of them write.
#[test]
fn the_standard_library_is_accepted() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib/std");
    let limits = CompilerLimits::default();
    let rows = std::fs::read_to_string(root.join("modules.wfg")).expect("the library's graph");
    let written = rows.replace("pkg::snapshot: [pkg::time];\n", "");
    assert_ne!(written, rows, "the active library's graph has the snapshot module");
    let graph = crate::form_module_graph(SourceInput::new("modules.wfg", written.as_bytes()), limits)
        .expect("the graph forms");
    let sources = crate::discover_module_sources(&root, &graph).expect("its sources");
    let mut reordered = 0;
    let texts = sources
        .iter()
        .map(|source| {
            let mut text = String::from_utf8(source.bytes.to_vec()).expect("a source is text");
            for read in ["address", "source"] {
                let written = format!("reads(cancel), reads({read})");
                reordered += text.matches(&written).count();
                text = text.replace(&written, &format!("reads({read}), reads(cancel)"));
            }
            text
        })
        .collect::<Vec<_>>();
    assert_eq!(reordered, 3, "`tcp_connect`, `send_once` and `write_once`");
    let inputs = sources
        .iter()
        .zip(&texts)
        .map(|(source, text)| SourceInput::new(&source.logical_path, text.as_bytes()).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    assert!(inputs.len() > 10, "the library is read: {} files", inputs.len());
    if let Err(failure) = crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft) {
        panic!("{failure}");
    }
}
