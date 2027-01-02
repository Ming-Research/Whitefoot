//! A contract of `define`s that each use the one before it twice. Written out as a tree the last
//! one doubles with every step; every count here grows with the number of `define`s. The sizes stay
//! small because the specification forms no relation of more than 4096 nodes [REL-2].

use super::relation::recording::{FormationRecord, Recording};
use super::tallies::{Counting, Tally};
use crate::{CompilerLimits, SourceInput, check};

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const SMALL: usize = 8;
const LARGE: usize = 10;

/// `d0 = first`, then each later `dN` is `next(dN-1)`, up to `d{size - 1}`.
fn chain(size: usize, first: &str, next: impl Fn(&str) -> String) -> String {
    let mut defines = format!("  define d0 = {first};\n");
    for index in 1..size {
        let before = format!("d{}", index - 1);
        defines.push_str(&format!("  define d{index} = {};\n", next(&before)));
    }
    defines
}

fn function(name: &str, parameters: &str, contract: &str, body: &str) -> String {
    let contract = if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{contract}}}")
    };
    format!(
        "fn {name}({parameters}) -> result: unit pure{contract} {{\n{body}  return unit;\n}}\n\n"
    )
}

/// The specification check's rejection of `source`, or `accepted`, and what it counted.
fn counted(source: &str) -> (String, Counting) {
    let counting = Counting::start();
    let outcome = check(
        &[SourceInput::new("chain.wf", source.as_bytes())],
        CompilerLimits::default(),
    );
    (
        outcome.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned()),
        counting,
    )
}

/// Each of `tallies` counts something in `check(SMALL)`, and in
/// `check(LARGE)`, a quarter as long again, at most twice that; a walk of the
/// chain as a tree counts four times as much. Neither size passes the limit
/// on a relation's nodes, which would end the walk early. Returns the two
/// answers.
fn grows_with_the_chain(
    tallies: &[Tally],
    check: impl Fn(usize) -> (String, Counting),
) -> [String; 2] {
    let (small_said, small) = check(SMALL);
    let (large_said, large) = check(LARGE);
    for said in [&small_said, &large_said] {
        assert!(!said.contains("TooManyNodes"), "{said:.2000}");
    }
    for &tally in tallies {
        let (few, many) = (small.of(tally), large.of(tally));
        assert!(
            few > 0 && many <= 2 * few,
            "{few} at {SMALL} defines, {many} at {LARGE}; {large_said:.2000}"
        );
    }
    [small_said, large_said]
}

/// The formed relation of each requirement whose clause contains `written`.
fn formed(records: &[FormationRecord], written: &str) -> Vec<String> {
    records
        .iter()
        .filter(|record| record.spelling.contains(written))
        .map(|record| format!("{:?}", record.new.as_ref().expect("the clause forms")))
        .collect()
}

#[test]
fn each_define_of_a_chain_is_formed_once_in_a_range_clause_and_its_endpoint() {
    let program = |size: usize| {
        let last = size - 1;
        let contract = format!(
            "{}  requires forall below(k in 0_u64..d{last}): k < n;\n  requires forall small(k in 0_u64..v^.len): v^[k] < d{last};\n",
            chain(size, "n + n", |before| format!("{before} + {before}")),
        );
        let need = function("need", "v: &[u64], n: u64", &contract, "");
        let relay = function("relay", "v: &[u64], n: u64", "", "  need(v: v, n: n);\n");
        format!("{need}{relay}{MAIN}")
    };
    grows_with_the_chain(&[Tally::Define], |size| counted(&program(size)));
}

#[test]
fn a_chain_forms_the_relation_its_value_written_out_forms() {
    let clause =
        |value: &str| format!("  requires forall small(k in 0_u64..v^.len): v^[k] < {value};\n");
    let contract = chain(SMALL, "n + n", |before| format!("{before} + {before}")) + &clause("d7");
    let need = function("need", "v: &[u64], n: u64", &contract, "");
    let flat = function(
        "flat",
        "v: &[u64], n: u64",
        &clause("256_u64 * n"),
        "  need(v: v, n: n);\n",
    );
    let recording = Recording::start();
    let (said, _) = counted(&format!("{need}{flat}{MAIN}"));
    let records = recording.finish();
    let (chained, written) = (formed(&records, "d7"), formed(&records, "256_u64 * n"));
    assert!(
        !chained.is_empty() && chained.first() == written.first(),
        "{chained:?}\n{written:?}\n{said}"
    );
}

#[test]
fn chains_that_differ_at_their_first_define_form_different_relations() {
    let need = |name: &str, first: &str| {
        let contract = chain(SMALL, first, |before| format!("imin({before}, {before})"))
            + &format!("  requires d7 < 4_u64 + {name};\n");
        function(
            &format!("need_{name}"),
            &format!("n: u64, {name}: u64"),
            &contract,
            "",
        )
    };
    let recording = Recording::start();
    let (said, _) = counted(&format!(
        "{}{}{}{MAIN}",
        need("a", "imin(n, n)"),
        need("b", "imin(n, 1_u64)"),
        need("c", "imin(n, n)")
    ));
    let records = recording.finish();
    let value = |name: &str| {
        records
            .iter()
            .find(|record| record.spelling.contains(&format!("4_u64 + {name}")))
            .map(|record| record.new.clone().expect("the clause forms"))
            .unwrap_or_else(|| panic!("the requirement of need_{name} is formed: {said}"))
    };
    assert_ne!(value("a"), value("b"));
    assert_eq!(value("a"), value("c"));
}

#[test]
fn a_chain_of_applications_is_built_and_evaluated_once_per_define() {
    let program = |size: usize| {
        let last = size - 1;
        let defines = chain(size, "imin(n, n)", |before| {
            format!("imin({before}, {before})")
        });
        let need = function(
            "need",
            "n: u64",
            &format!("{defines}  requires d{last} < 4_u64;\n  requires d{last} != 2_u64;\n"),
            "",
        );
        let relay = function(
            "relay",
            "n: u64",
            &format!("{defines}  requires d{last} < 4_u64;\n"),
            "  need(n: n);\n",
        );
        format!("{need}{relay}{MAIN}")
    };
    let said = grows_with_the_chain(
        &[Tally::Application, Tally::Term, Tally::Comparison],
        |size| counted(&program(size)),
    );
    for said in said {
        assert!(
            said.contains("REL-6") && said.len() < 8_000,
            "{} bytes: {said:.2000}",
            said.len()
        );
    }
}

/// A sum in a row's operand is the program's own value and one elsewhere the
/// relation's integer, so a `define` may be formed for each, and neither
/// doubles along a chain: one of sums below a row, or one whose every step is
/// a row of a sum of the step before.
#[test]
fn a_chain_of_sums_below_a_row_is_built_and_evaluated_once_per_define() {
    for (first, step, tallies) in [
        ("n + n", None, [Tally::Define, Tally::Application]),
        (
            "iand(n, 7_u64)",
            Some("7_u64"),
            [Tally::Define, Tally::Application],
        ),
    ] {
        let program = |size: usize| {
            let mut defines = format!("  define d0 = {first};\n");
            for index in 1..size {
                let before = index - 1;
                defines.push_str(&match step {
                    None => format!("  define d{index} = d{before} + d{before};\n"),
                    Some(mask) => format!("  define s{index} = d{before} + d{before};\n  define d{index} = iand(s{index}, {mask});\n"),
                });
            }
            let last = size - 1;
            defines.push_str(&format!("  define low = iand(d{last}, 7_u64);\n"));
            let need = function(
                "need",
                "n: u64",
                &format!("{defines}  requires low < 4_u64;\n"),
                "",
            );
            let relay = function(
                "relay",
                "n: u64",
                &format!("{defines}  requires low < 4_u64;\n"),
                "  need(n: n);\n",
            );
            format!("{need}{relay}{MAIN}")
        };
        let said = grows_with_the_chain(&tallies, |size| counted(&program(size)));
        assert_eq!(said, ["accepted", "accepted"], "{first}");
    }
}

/// Only the repair that restates a callee's requirement reads the names a
/// function may not take, so the declarations are indexed by them only where a
/// rejection asks, and once however many ask. The postconditions make the
/// functions be analyzed in more than one group.
#[test]
fn the_names_of_a_restatement_are_indexed_once_and_only_for_a_rejection() {
    let levels = "fn base(n: u64) -> r: u64 pure contract {\n  ensures r <= n;\n} {\n  return n;\n}\n\nfn over(n: u64) -> r: u64 pure contract {\n  ensures r <= n;\n} {\n  let x = base(n: n);\n  return x;\n}\n\n";
    let (said, counting) = counted(&format!("{levels}{MAIN}"));
    assert_eq!(said, "accepted");
    assert_eq!(counting.of(Tally::NameIndex), 0);

    // A requirement past the text bound at two calls, each of which is offered
    // the restatement.
    let defines = chain(SMALL, "n + n", |d| format!("{d} + {d}"));
    let need = function(
        "need",
        "v: &[u64], n: u64",
        &format!("{defines}  requires forall small(k in 0_u64..v^.len): v^[k] < d7;\n"),
        "",
    );
    let callers = ["first", "second"]
        .map(|name| {
            function(
                name,
                "v: &[u64], n: u64",
                "  requires forall held(k in 0_u64..0_u64): v^[k] < n;\n",
                "  need(v: v, n: n);\n",
            )
        })
        .concat();
    let (said, counting) = counted(&format!("{levels}{need}{callers}{MAIN}"));
    assert!(
        said.contains("restate the requirement of `need`"),
        "{said:.2000}"
    );
    assert_eq!(counting.of(Tally::NameIndex), 1);
}

/// [REL-1, REL-2] Each extra definition doubles the number of occurrences
/// after substitution. At 8, 9 and 10 definitions we are below the node
/// ceiling but above the threshold for writing the expansion in a message.
fn check_doubled_definitions(
    program: impl Fn(&str, &str) -> String,
    check_answer: impl Fn(&str, &str),
) {
    let readings = [8, 9, 10].map(|size| {
        let defines = chain(size, "n + n", |d| format!("{d} + {d}"));
        let last = format!("d{}", size - 1);
        let (said, counts) = counted(&format!("{}{MAIN}", program(&defines, &last)));
        check_answer(&said, &last);
        (counts.of(Tally::Define), said.len())
    });
    let [(first, short), (middle, between), (last, long)] = readings;
    assert!(
        first > 0 && middle <= 2 * first && last <= 2 * first,
        "{readings:?}"
    );
    assert!(
        between <= 2 * short && long <= 2 * short && long < 8_000,
        "{readings:?}"
    );
}

/// [REL-6] A caller cannot use the callee's definition as a local name.
/// A repair may introduce it together with the definitions it depends on.
#[test]
fn a_call_describes_the_value_of_a_long_chain_in_the_callee() {
    check_doubled_definitions(
        |defines, last| {
            let clauses =
                format!("{defines}  requires forall small(k in 0_u64..v^.len): v^[k] < {last};\n");
            let need = function("need", "v: &[u64], n: u64", &clauses, "");
            let caller = function(
                "caller",
                "v: &[u64], m: u64",
                "  requires forall held(k in 0_u64..0_u64): v^[k] < m;\n",
                "  need(v: v, n: m);\n",
            );
            need + &caller
        },
        |said, last| {
            let described = format!("‹the value {last} that the callee's contract defines›");
            assert!(
                said.contains("REL-6") && said.contains(&described),
                "{said:.2000}"
            );
            assert!(
                said.contains("restate the requirement of `need`"),
                "{said:.2000}"
            );
        },
    );
}

/// [INV-2] Only a contract can bind definitions. Use its bound to prove
/// the invariant at the construction and at the return of the value.
#[test]
fn a_type_invariant_follows_from_a_shared_chain_in_a_requirement() {
    check_doubled_definitions(
        |defines, last| {
            format!(
                "struct Limited {{\n  value: u64;\n  invariant small(item): item.value <= 1024_u64;\n}}\n\nfn make(n: u64) -> r: Limited pure contract {{\n{defines}  requires {last} <= 1024_u64;\n}} {{\n  return Limited(value: n);\n}}\n\n"
            )
        },
        |said, _| assert_eq!(said, "accepted"),
    );
}

/// [CALL-6] A member's contract is formed even before any binding.
#[test]
fn an_interface_member_shares_the_definitions_of_its_contract() {
    check_doubled_definitions(
        |defines, last| {
            format!(
                "interface Bound {{\n  fn limit(n: u64) -> r: u64 pure contract {{\n{}    requires {last} <= 1024_u64;\n  }};\n}}\n\n",
                defines.replace("  define ", "    define ")
            )
        },
        |said, _| assert_eq!(said, "accepted"),
    );
}
