//! What surrounds a carried invariant's rejection and does not change it
//! [REL-6, MOD-8]: the module that declares the type, and a cache. Where several carried invariants
//! fail, which of them the rejection names [REL-6, DIAG-4].

use super::{MAIN, rejected, span};
use crate::driver::tests::{CacheDirectory, module_inputs};
use crate::{CompilationFailure, CompilerLimits, DiagnosticFormat, SourceInput};

const PAIR: &str = "public struct Pair {
  public readonly first: u64;
  public readonly second: u64;
  invariant ordered(pair): pair.first <= pair.second;
}

";

const INTERFACE: &str =
    "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the case.\";\n";

/// The value of a frozen object handed on whole, whose order nothing gives,
/// since no reference to the object owns it [TYPE-12, INV-2], and the same one
/// where a test gives it.
fn body(tested: bool) -> String {
    let (open, close) = if tested {
        (
            "  if pairs^.inner.first <= pairs^.inner.second {\n    set got = ",
            "\n  }\n  return got;",
        )
    } else {
        ("  set got = ", "\n  return got;")
    };
    format!(
        "fn look(pair: &Pair) -> first: u64 reads(pair.first) {{
  return pair^.first;
}}

fn hand(pairs: &Frozen<Pair>) -> got: u64 reads(pairs) {{
  let got = 0_u64;
{open}look(pair: &pairs^.inner);{close}
}}
{MAIN}"
    )
}

/// The lines of the rejection that say what is owed and how to repair it.
fn said(failure: &CompilationFailure) -> Vec<String> {
    let text = failure.to_string();
    let said = text
        .lines()
        .filter(|line| {
            [
                "source:",
                "marker:",
                "place:",
                "instance:",
                "atom:",
                "disposition:",
                "mechanical_fix:",
            ]
            .iter()
            .any(|field| line.trim_start().starts_with(field))
        })
        .map(str::to_owned)
        .collect::<Vec<_>>();
    assert_eq!(said.len(), 7, "{text}");
    said
}

/// [REL-3, REL-6] a type's invariant is owed alike where the type is declared
/// in the module that hands the value on and where another module declares it.
/// [MOD-8] A check of either program says the same without a cache, with a cold
/// one and with a warm one.
#[test]
fn the_declaring_module_and_a_cache_change_no_rejection() {
    let limits = CompilerLimits::default();
    let own_interface = format!("{PAIR}{INTERFACE}");
    let own = |body: &str| {
        (
            "pkg: [std::process];\n\nentry main = pkg::main;\n",
            vec![
                ("module.wfm", own_interface.clone()),
                ("main.wf", body.to_owned()),
            ],
        )
    };
    let other = |body: &str| {
        (
            "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry main = pkg::main;\n",
            vec![
                ("pairs/module.wfm", PAIR.trim_end().to_owned() + "\n"),
                ("module.wfm", INTERFACE.to_owned()),
                (
                    "main.wf",
                    format!("alias Pair = pkg::pairs::Pair;\n\n{body}"),
                ),
            ],
        )
    };
    let judged = |(graph, records): (&str, Vec<(&str, String)>)| {
        let graph =
            crate::form_module_graph(SourceInput::new("modules.wfg", graph.as_bytes()), limits)
                .expect("the graph forms");
        let records = records
            .iter()
            .map(|(path, text)| (*path, text.as_bytes()))
            .collect::<Vec<_>>();
        let inputs = module_inputs(&graph, &records);
        let first = crate::check_module_program(&graph, &inputs, limits);
        let directory = CacheDirectory::new("type-invariant");
        let cache = directory.open();
        let rendered = |verdict: &Result<(), CompilationFailure>| {
            verdict
                .as_ref()
                .err()
                .map(|failure| failure.render(DiagnosticFormat::Json))
        };
        for state in ["cold", "warm"] {
            let kept = crate::check_module_program_with_cache(&graph, &inputs, limits, &cache);
            assert_eq!(
                rendered(&first),
                rendered(&kept),
                "a {state} cache changes nothing"
            );
        }
        first
    };
    let broken = [judged(own(&body(false))), judged(other(&body(false)))].map(|verdict| {
        let failure = verdict.expect_err("nothing gives the pair's order");
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        said(&failure)
    });
    assert_eq!(
        broken[0], broken[1],
        "the module that declares the type changes nothing"
    );
    for program in [own(&body(true)), other(&body(true))] {
        assert!(judged(program).is_ok(), "the test gives the pair's order");
    }
}

/// Two invariants of one type broken in the reverse of their declaration
/// order.
const TWO_INVARIANTS: &str =
    include_str!("../../../../tests/conformance/cases/inv2-neg-two-invariants-broken.wf");

const SEALED: &str = "struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

";

/// [REL-6, DIAG-4] Where several carried invariants fail, the rejection names
/// the first by the site in source order, then the parameter or argument, then
/// the carried set's order, whatever order the writes broke them in.
#[test]
fn the_first_of_several_broken_invariants_is_reported() {
    let sealed = |functions: &str| format!("{SEALED}{functions}{MAIN}");
    for (name, source, instance, site) in [
        (
            "declaration order",
            TWO_INVARIANTS.to_owned(),
            "p^.a <= 30_u64",
            "return unit;",
        ),
        (
            "parameter order",
            sealed(
                "fn both(p: &Sealed, q: &Sealed) -> result: unit writes(p), writes(q) {
  set q^.value = 31_u64;
  set p^.value = 31_u64;
  return unit;
}
",
            ),
            "p^.value <= 30_u64",
            "return unit;",
        ),
        (
            "argument order",
            sealed(
                "fn take(one: Sealed, two: Sealed) -> result: unit pure {
  return unit;
}

fn send(x: Sealed, y: Sealed) -> result: unit pure {
  set y.value = 31_u64;
  set x.value = 31_u64;
  take(one: x, two: y);
  return unit;
}
",
            ),
            "x.value <= 30_u64",
            "take(one: x, two: y)",
        ),
        (
            "exit order",
            sealed(
                "fn leave(p: &Sealed, c: Bool) -> result: unit writes(p) {
  set p^.value = 31_u64;
  if c {
    return unit;
  }
  return unit;
}
",
            ),
            "p^.value <= 30_u64",
            "return unit;",
        ),
        (
            "a call before the exit",
            sealed(
                "fn look(it: &Sealed) -> result: unit pure {
  return unit;
}

fn relay(p: &Sealed) -> result: unit writes(p) {
  set p^.value = 31_u64;
  look(it: p);
  return unit;
}
",
            ),
            "p^.value <= 30_u64",
            "look(it: p)",
        ),
    ] {
        let (failure, _) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{name}: {failure}");
        assert!(
            failure
                .to_string()
                .contains(&format!("\n  instance: {instance}\n")),
            "{name}: {failure}"
        );
        // The first such text after the function's first write is the site.
        let write = source.find("  set ").expect("a write");
        let start = write + source[write..].find(site).expect("the site is written");
        let cited = span(&failure);
        assert_eq!(cited.start, start, "{name}: {failure}");
        assert!(source[cited].starts_with(site), "{name}: {failure}");
    }
}
