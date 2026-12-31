//! Which of a program's types a build lays out for its target [STOR-6].

use super::module_inputs;
use crate::{CompilationFailureKind, CompilerLimits, OverlapLowering, SourceInput, check, compile};

/// [STOR-6] the target lays out what the build materializes: a declared type
/// that no emitted function mentions, one behind an uncalled generic body
/// included, has no layout to fail. A mention anywhere below a parameter, a
/// Box or a called generic's body still stops the build.
#[test]
fn only_a_materialized_type_must_fit_the_target() {
    const GIANT: &str = "struct Giant {\n  words: Array<u64, 2305843009213693952>;\n}\n\n";
    const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    const GENERIC: &str = "fn allocate<T>(count: u64) -> result: unit pure contract {\n  requires count <= 1_u64;\n} {\n  let cells = box_slots_new::<Giant>(capacity: count);\n  free_empty(window: move cells);\n  return unit;\n}\n\n";
    let built = |rest: &str| {
        let source = format!("{GIANT}{rest}");
        let input = [SourceInput::new("giant.wf", source.as_bytes())];
        check(&input, CompilerLimits::default()).expect("the source is accepted");
        compile(&input, CompilerLimits::default())
    };
    for unused in [MAIN.to_owned(), format!("{GENERIC}{MAIN}")] {
        built(&unused).expect("no emitted function holds a Giant");
    }
    for used in [
        format!("fn take(value: Giant) -> result: unit pure {{\n  return unit;\n}}\n\n{MAIN}"),
        format!("fn take(value: Box<Giant>) -> result: unit pure {{\n  return unit;\n}}\n\n{MAIN}"),
        format!(
            "{GENERIC}{}",
            MAIN.replace("  return", "  allocate::<u8>(count: 0_u64);\n  return")
        ),
    ] {
        let failure = built(&used).expect_err("the target cannot lay out a Giant");
        assert_eq!(failure.kind(), CompilationFailureKind::TargetLayout);
        assert_eq!(failure.rule_id(), None);
    }
}

/// [STOR-6] a type an emitted function holds is laid out whichever route
/// leads to it: a payload, a frozen or a shared value, an array element, a
/// range's element, or a chain of them.
#[test]
fn every_route_to_a_held_type_is_laid_out() {
    for ty in [
        "Option<Giant>",
        "Frozen<Giant>",
        "Shared<Giant>",
        "Array<Giant, 2>",
        "&[Giant]",
        "Box<Slots<Giant>>",
        "Option<Box<Option<Frozen<Giant>>>>",
    ] {
        let source = format!(
            "struct Giant {{\n  words: Array<u64, 2305843009213693952>;\n}}\n\nfn take(value: {ty}) -> result: unit pure {{\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        let input = [SourceInput::new("giant.wf", source.as_bytes())];
        check(&input, CompilerLimits::default())
            .unwrap_or_else(|failure| panic!("{ty} is accepted: {failure}"));
        let failure = match compile(&input, CompilerLimits::default()) {
            Ok(_) => panic!("{ty} holds a Giant and was laid out"),
            Err(failure) => failure,
        };
        assert_eq!(
            failure.kind(),
            CompilationFailureKind::TargetLayout,
            "{ty}: {failure}"
        );
    }
}

/// [MOD-9, STOR-6] an entry's build lays out the types its own functions
/// reach, not those of another function of the same module.
#[test]
fn an_entry_lays_out_only_the_types_it_reaches() {
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg: [std::fs, std::io, std::process, std::text];\n\nentry app = pkg::main;\n\nentry wide = pkg::wide;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let records: Vec<(&str, &[u8])> = vec![
        (
            "module.wfm",
            b"public fn main() -> status: std::process::ExitStatus pure doc \"Runs the program.\";\n\npublic fn wide() -> status: std::process::ExitStatus pure doc \"Holds a value no target lays out.\";\n",
        ),
        ("main.wf", b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"),
        (
            "wide.wf",
            b"struct Giant {\n  words: Array<u64, 2305843009213693952>;\n}\n\nfn wide() -> status: std::process::ExitStatus pure {\n  let cells = box_slots_new::<Giant>(capacity: 0_u64);\n  free_empty(window: move cells);\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
    ];
    let inputs = module_inputs(&graph, &records);
    let build = |entry| {
        crate::compile_module_program(
            &graph,
            &inputs,
            crate::ModuleEntry::Named(entry),
            CompilerLimits::default(),
            OverlapLowering::Off,
        )
    };
    build("app").expect("the entry reaches no Giant");
    let failure = build("wide").expect_err("the entry allocates slots of Giant");
    assert_eq!(failure.kind(), CompilationFailureKind::TargetLayout);
}
