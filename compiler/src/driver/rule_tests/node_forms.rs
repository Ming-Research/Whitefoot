//! [REL-2] what counts as one expression node of a relation. The reference is the Lean model's
//! `Term.size` and `Rel.size`: `NodeCounts.lean` under `proof/Fixtures` guards the sizes of the
//! same forms, read from source text. Each form is padded to 4096 nodes, where the specification
//! does not refuse it for its size, and to 4097, where it does.

use std::fmt::Write as _;

use super::judge;

/// Each form with its nodes and the clause that may hold it.
const FORMS: [(usize, &str, &str); 14] = [
    (1, "requires", "i"),
    (1, "requires", "7_u64"),
    (2, "requires", "p.low"),
    (3, "requires", "r^.low"),
    (3, "requires", "a^.len"),
    (4, "requires", "a^[1_u64]"),
    (10, "requires", "a^[d2]"),
    (3, "requires", "lesser"),
    (2, "requires", "wide"),
    (9, "requires", "2_u64 * d2"),
    (5, "requires", "2_u64 *(i + d0)"),
    (1, "ensures", "result"),
    (4, "ensures", "entry(r)^.low"),
    (4, "ensures", "entry(r^.low)"),
];

/// The definitions every program here writes: `d<k>` has `2^(k + 1) - 1`
/// nodes.
fn program(clauses: &str) -> String {
    let mut source = String::from(
        "struct Span {\n  low: u64;\n}\n\nfn probe(i: u64, small: u32, p: Span, r: &Span, a: &Array<u64, 16>) -> result: u64 reads(a), writes(r) contract {\n  define d0 = i;\n",
    );
    for at in 1..=10 {
        writeln!(
            source,
            "  define d{at} = d{before} + d{before};",
            before = at - 1
        )
        .expect("a string takes text");
    }
    source.push_str("  define lesser = imin(i, i);\n  define wide = cvt::<u32, u64>(small);\n");
    source.push_str(clauses);
    source.push_str("} {\n  let seen = a^[0_u64];\n  set r^.low = seen;\n  return seen;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

/// An expression of `nodes` nodes, at least one and at most 4096: `i` or
/// `p.low`, and a sum with `d<k>`, which adds `2^(k + 1)` nodes, for each
/// power left.
fn sum(nodes: usize) -> String {
    let (mut text, rest) = if nodes % 2 == 1 {
        ("i".to_owned(), nodes - 1)
    } else {
        ("p.low".to_owned(), nodes - 2)
    };
    for at in (0..=10).rev() {
        if rest & (1 << (at + 1)) != 0 {
            write!(text, " + d{at}").expect("a string takes text");
        }
    }
    text
}

/// Whether the specification refuses the program of `clauses` for its nodes; a later verdict is of
/// another question, and a refusal of its text or grammar is a fault of the program here.
fn too_many(clauses: &str) -> bool {
    match judge(&program(clauses)) {
        Ok(()) => false,
        Err(failure) => {
            let text = format!("{failure}\n");
            let rule = failure
                .rule_id()
                .unwrap_or_else(|| panic!("{clauses}{text}"));
            assert!(
                !rule.starts_with("FORM-") && !rule.starts_with("GRAM-"),
                "{clauses}{text}"
            );
            assert!(
                !text.contains("reason: ") || text.contains("reason: TooManyNodes"),
                "{clauses}{text}"
            );
            text.contains("reason: TooManyNodes")
        }
    }
}

/// Each form, a side of a comparison padded to the limit and past it.
#[test]
fn each_form_counts_the_nodes_the_lean_model_counts() {
    for (size, clause, form) in FORMS {
        let padded = |nodes: usize| format!("  {clause} {form} <= {};\n", sum(nodes - 1 - size));
        assert!(!too_many(&padded(4096)), "{form} has at most {size} nodes");
        assert!(too_many(&padded(4097)), "{form} has at least {size} nodes");
    }
}

/// A truth row and a domain atom are one node each over their operands: a
/// comparison of 4096 nodes forms, and `bnot` of it does not.
#[test]
fn each_relation_counts_one_node_over_its_operands() {
    // `e<k>` has `2^(k + 1)` nodes.
    let mut even = String::from("  define e0 = p.low;\n");
    for at in 1..=10 {
        writeln!(
            even,
            "  define e{at} = e{before} + d{before};",
            before = at - 1
        )
        .expect("a string takes text");
    }
    let negated = |left: &str, right: &str| {
        format!("{even}  define below = {left} < {right};\n  requires bnot(below);\n")
    };
    assert!(!too_many(&negated("d10", "d10")), "2047 + 2047 + 2 nodes");
    assert!(too_many(&negated("e10", "d10")), "2048 + 2047 + 2 nodes");
    assert!(
        !too_many(&format!("{even}  requires e10 +defined d10;\n")),
        "2048 + 2047 + 1 nodes"
    );
    assert!(
        too_many(&format!("{even}  requires e10 +defined e10;\n")),
        "2048 + 2048 + 1 nodes"
    );
}
