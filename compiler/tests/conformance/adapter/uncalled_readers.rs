//! The readers a `run` case carries and nothing calls.
//!
//! [OP-13] builds a runtime-capacity `Array` and a `Segments` only over a copy
//! element, so no program holds one of a non-copy element and no program can
//! call a reader of its element. Such a reader is still accepted [OWN-13], and
//! a `run` case carries it uncalled so that the case's build lowers and emits
//! it. The case reaches its exit status whether or not the reader was lowered,
//! so this test finds the reader's definition in the module the compiler emits
//! for the case's own source.

use whitefoot::{CompilerLimits, SourceInput, compile};

use super::super::corpus::{self, Expectation};

/// Each `run` case that carries readers nothing calls, with those readers'
/// source names.
const UNCALLED: [(&str, &[&str]); 1] = [(
    "own13-pos-affine-element-matched-through-reference",
    &["runtime_array_element", "segment_element"],
)];

/// Whether `module` defines the function emitted for the source function
/// `name`: a `define` line naming its symbol `@wf_<name>`.
fn defines(module: &str, name: &str) -> bool {
    let symbol = format!("@wf_{name}(");
    module
        .lines()
        .any(|line| line.starts_with("define ") && line.contains(&symbol))
}

#[test]
fn each_reader_a_run_case_carries_uncalled_is_emitted() {
    let cases = corpus::load();
    let mut missing = Vec::new();
    for (id, readers) in UNCALLED {
        let case = cases
            .iter()
            .find(|case| case.id == id)
            .unwrap_or_else(|| panic!("{id} is a manifest case"));
        assert!(
            matches!(case.expect, Expectation::Run(_)),
            "{id} is a run case"
        );
        let source = case.source();
        let path = case.logical_path();
        let module = compile(
            &[SourceInput::new(&path, &source)],
            CompilerLimits::default(),
        )
        .unwrap_or_else(|failure| panic!("{id} compiles: {failure}"))
        .into_string();
        missing.extend(
            readers
                .iter()
                .filter(|reader| !defines(&module, reader))
                .map(|reader| format!("{id}: {reader}")),
        );
    }
    assert!(
        missing.is_empty(),
        "each reader nothing calls is defined in its case's emitted module: {missing:?}"
    );
}
