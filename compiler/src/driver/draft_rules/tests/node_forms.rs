//! [REL-2] what counts as one expression node of a relation. The reference
//! is the Lean model's `Term.size` and `Rel.size`: `NodeCounts.lean` under
//! `proof/Fixtures` states the sizes of the same forms, read from the same
//! text. Each form is padded to 4096 nodes, where the draft does not refuse
//! it for its size, and to 4097, where it does.

use std::fmt::Write as _;

use super::judge;
use crate::RuleSet;

const SHARED: &str = include_str!("../../../../../proof/Fixtures/NodeCounts.lean");

/// The definitions every program here writes: `d<k>` has `2^(k + 1) - 1`
/// nodes.
fn program(clauses: &str) -> String {
    let mut source = String::from(
        "struct Span {\n  low: u64;\n}\n\nfn probe(i: u64, small: u32, p: Span, r: &Span, a: &Array<u64, 16>) -> result: u64 reads(a), writes(r) contract {\n  define d0 = i;\n",
    );
    for at in 1..=10 {
        writeln!(source, "  define d{at} = d{before} + d{before};", before = at - 1).expect("a string takes text");
    }
    source.push_str("  define wrapped = i +wrap i;\n  define wide = cvt::<u32, u64>(small);\n");
    source.push_str(clauses);
    source.push_str("} {\n  let seen = a^[0_u64];\n  set r^.low = seen;\n  return seen;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

/// An expression of `nodes` nodes, at least one and at most 4096: `i` or
/// `p.low`, and a sum with `d<k>`, which adds `2^(k + 1)` nodes, for each
/// power left.
fn sum(nodes: usize) -> String {
    let (mut text, rest) = if nodes % 2 == 1 { ("i".to_owned(), nodes - 1) } else { ("p.low".to_owned(), nodes - 2) };
    for at in (0..=10).rev() {
        if rest & (1 << (at + 1)) != 0 {
            write!(text, " + d{at}").expect("a string takes text");
        }
    }
    text
}

/// Whether the draft refuses the program of `clauses` for its nodes; any
/// other verdict is of another question.
fn too_many(clauses: &str) -> bool {
    match judge(&program(clauses), RuleSet::Draft) {
        Ok(()) => false,
        Err(failure) => {
            let text = format!("{failure}\n");
            assert_ne!(failure.rule_id(), None, "{clauses}{text}");
            assert!(!text.contains("reason: ") || text.contains("reason: TooManyNodes"), "{clauses}{text}");
            text.contains("reason: TooManyNodes")
        }
    }
}

/// Each form of the shared table, a side of a comparison padded to the
/// limit and past it.
#[test]
fn each_form_counts_the_nodes_the_lean_model_counts() {
    let rows = SHARED
        .lines()
        .filter_map(|line| line.trim().strip_prefix("-- form "))
        .map(|row| {
            let (size, rest) = row.split_once(' ').expect("a size");
            let (clause, form) = rest.split_once(' ').expect("a clause");
            (size.parse::<usize>().expect("a number"), clause, form)
        })
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 14, "{rows:?}");
    for (size, clause, form) in rows {
        let padded = |nodes: usize| format!("  {clause} {form} <= {};\n", sum(nodes - 1 - size));
        assert!(!too_many(&padded(4096)), "{form} has at most {size} nodes");
        assert!(too_many(&padded(4097)), "{form} has at least {size} nodes");
    }
}

/// A truth row, a domain atom and a guard's variant atom are one node each.
#[test]
fn each_relation_counts_one_node_over_its_operands() {
    let below = |left: &str, right: &str| format!("  define below = {left} < {right};\n  requires bnot(below);\n");
    assert!(!too_many(&below("d10", "d10")), "2047 + 2047 + 1 + 1 nodes");
    let more = "  define more = d10 + i;\n";
    assert!(too_many(&format!("{more}{}", below("more", "d10"))), "2049 + 2047 + 1 + 1 nodes");
    assert!(!too_many("  requires d10 +defined d10;\n"), "2047 + 2047 + 1 nodes");
    assert!(too_many(&format!("{more}  requires more +defined d10;\n")), "2049 + 2047 + 1 nodes");
}
