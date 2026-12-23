//! Temporary (#1855): readonly endpoints and range clauses carried to a call.

use super::{MAIN, judge};
use crate::semantic::draft_decisions::decisions;
use crate::{CompilerLimits, RuleSet, SourceInput};

fn module(items: &str, rules: RuleSet) -> Result<(), crate::CompilationFailure> {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(
        SourceInput::new("modules.wfg", b"pkg: [std::process];\n\nentry main = pkg::main;\n"),
        limits,
    )
    .expect("graph");
    let interface = "public struct Node {\n  public readonly count: u64;\n  public tag: u64;\n}\n\npublic fn main() -> status: std::process::ExitStatus pure doc \"Runs the case.\";\n";
    let body = format!("{items}{MAIN}");
    let records: [(&str, &[u8]); 2] = [("module.wfm", interface.as_bytes()), ("main.wf", body.as_bytes())];
    let inputs = crate::driver::tests::module_inputs(&graph, &records);
    crate::check_module_program_under(&graph, &inputs, limits, rules)
}

#[test]
fn probe_1855() {
    let endpoint = |second: &str, bound: &str, end: &str| {
        format!("fn probe(nodes: &[Node], {second}) -> r: u64 reads(nodes) contract {{\n  requires {bound} < nodes^.len;\n}} {{\n  let n = 0_u64;\n  for (k in 0_u64..{end}) {{\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n}}\n")
    };
    let need = "fn need(source: &[Slots<u8, 8>], at: u64) -> r: u64 pure contract {\n  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k <= 3_u64;\n} {\n  return 0_u64;\n}\n\n";
    let call = |sum: &str, clause: &str| {
        format!("{need}fn probe(source: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  define at = {sum};\n  requires i < 3_u64;\n  requires at < source^.len;\n{clause}}} {{\n  let spot = {sum};\n  let r = need(source: source, at: spot);\n  return r;\n}}\n")
    };
    let clause = "  requires forall small(k in 0_u64..source^[at].len): k <= 3_u64;\n";
    let programs = [
        ("B1 readonly below b^.len", true, endpoint("b: &[u8]", "b^.len", "nodes^[b^.len].count")),
        ("B2 readonly below i", true, endpoint("i: u64", "i", "nodes^[i].count")),
        ("B3 writable below i", true, endpoint("i: u64", "i", "nodes^[i].tag")),
        ("B4 writable below b^.len", true, endpoint("b: &[u8]", "b^.len", "nodes^[b^.len].tag")),
        ("R1 i+1 carried to a call", false, call("i + 1_u64", clause)),
        ("R2 i*2 carried to a call", false, call("i * 2_u64", clause)),
        ("R3 10-i carried to a call", false, call("10_u64 - i", clause)),
        ("R4 i+1 with no clause (must reject)", false, call("i + 1_u64", "")),
        ("R5 i*2 with no clause (must reject)", false, call("i * 2_u64", "")),
    ];
    for (name, in_module, items) in programs {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (verdict, made) = decisions(|| {
                if in_module { module(&items, rules) } else { judge(&format!("{items}{MAIN}"), rules) }
            });
            let text = match verdict {
                Ok(()) => "ACCEPTED".to_owned(),
                Err(failure) => format!("{:?} {:?} :: {}", failure.kind(), failure.rule_id(), failure.to_string().replace('\n', " | ").chars().take(450).collect::<String>()),
            };
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| format!("{made:?}")).collect::<Vec<_>>().join(",").chars().take(160).collect::<String>();
            println!("PROBE {name} [{rules:?}] {text} {{{made}}}");
        }
    }
}
