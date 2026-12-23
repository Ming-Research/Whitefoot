//! What surrounds a carried invariant's rejection and does not change it
//! [REL-6, MOD-8]: the module that declares the type, and a cache that holds
//! the active checks of the same sources.

use super::MAIN;
use crate::driver::tests::{CacheDirectory, module_inputs};
use crate::{CompilationFailure, CompilerLimits, DiagnosticFormat, RuleSet, SourceInput};

const PAIR: &str = "public struct Pair {
  public readonly first: u64;
  public readonly second: u64;
  invariant ordered(pair): pair.first <= pair.second;
}

";

const INTERFACE: &str =
    "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the case.\";\n";

/// A formation nothing orders, and the same one where a requirement does.
fn body(ordered: bool) -> String {
    let contract = if ordered { " contract {\n  requires at <= 4_u64;\n}" } else { "" };
    format!("fn make(at: u64) -> made: Pair pure{contract} {{\n  let made = Pair(first: at, second: 4_u64);\n  return made;\n}}\n{MAIN}")
}

/// The lines of the rejection that say what is owed and how to repair it.
fn said(failure: &CompilationFailure) -> Vec<String> {
    let text = failure.to_string();
    let said = text
        .lines()
        .filter(|line| {
            ["source:", "marker:", "place:", "instance:", "atom:", "disposition:", "mechanical_fix:"]
                .iter()
                .any(|field| line.trim_start().starts_with(field))
        })
        .map(str::to_owned)
        .collect::<Vec<_>>();
    assert_eq!(said.len(), 7, "{text}");
    said
}

/// [REL-3, REL-6] a type's invariant is owed alike where the type is declared
/// in the module that forms the value and where another module declares it.
/// [MOD-8] The draft's check of either program says the same before and after
/// the active checks of it, cold and warm, have filled a cache.
#[test]
fn the_declaring_module_and_a_cache_change_no_rejection() {
    let limits = CompilerLimits::default();
    let own_interface = format!("{PAIR}{INTERFACE}");
    let own = |body: &str| {
        (
            "pkg: [std::process];\n\nentry main = pkg::main;\n",
            vec![("module.wfm", own_interface.clone()), ("main.wf", body.to_owned())],
        )
    };
    let other = |body: &str| {
        (
            "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry main = pkg::main;\n",
            vec![
                ("pairs/module.wfm", PAIR.trim_end().to_owned() + "\n"),
                ("module.wfm", INTERFACE.to_owned()),
                ("main.wf", format!("alias Pair = pkg::pairs::Pair;\n\n{body}")),
            ],
        )
    };
    let judged = |(graph, records): (&str, Vec<(&str, String)>)| {
        let graph = crate::form_module_graph(SourceInput::new("modules.wfg", graph.as_bytes()), limits)
            .expect("the graph forms");
        let records = records.iter().map(|(path, text)| (*path, text.as_bytes())).collect::<Vec<_>>();
        let inputs = module_inputs(&graph, &records);
        let draft = || crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft);
        let first = draft();
        let directory = CacheDirectory::new("draft-type-invariant");
        let cache = directory.open();
        for _ in 0..2 {
            let active = crate::check_module_program_with_cache(&graph, &inputs, limits, &cache);
            assert_eq!(active.is_ok(), first.is_ok(), "{active:?}");
        }
        let again = draft();
        let rendered = |verdict: &Result<(), CompilationFailure>| {
            verdict.as_ref().err().map(|failure| failure.render(DiagnosticFormat::Json))
        };
        assert_eq!(rendered(&first), rendered(&again), "a cache changes nothing");
        first
    };
    let broken = [judged(own(&body(false))), judged(other(&body(false)))].map(|verdict| {
        let failure = verdict.expect_err("nothing orders the pair");
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        said(&failure)
    });
    assert_eq!(broken[0], broken[1], "the module that declares the type changes nothing");
    for program in [own(&body(true)), other(&body(true))] {
        assert!(judged(program).is_ok(), "the requirement orders the pair");
    }
}
