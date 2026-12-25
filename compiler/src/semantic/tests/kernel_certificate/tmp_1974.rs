//! Temporary (#1974): which swapped steps the new checker judges repeats.

use super::{fixture, named_step, prf1};
use crate::semantic::kernel::certificate::{Outcome, Premise, Step};
use crate::semantic::kernel::certificate::rejection::Condition;
use crate::semantic::kernel::relation::recording::Site;
use crate::semantic::kernel::relation::{Arguments, CompareOp, Operand, Written, WrittenComparison};

fn show(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Rejected(_) => match &prf1(outcome).condition {
            Condition::Repeated { earlier } => format!("REPEATED {earlier}"),
            other => format!("rejected {other:?} at {:?}", prf1(outcome).step),
        },
        other => format!("{other:?}").chars().take(160).collect(),
    }
}

/// Two integer comparisons `(a <= b)`, `(b <= a)`, their operator changed.
#[test]
fn integer_steps() {
    let items = "fn inner(p: u64, a: u64, b: u64, c: u64, q: u64) -> r: u64 pure contract {\n  requires a <= b;\n  requires b <= a;\n  requires b <= c;\n  requires c <= b;\n} {\n  invariant fits: p <= q {\n    use (a <= b);\n    use (b <= a);\n    use (b <= c);\n  }\n  return p;\n}\n";
    for (op, written) in [(CompareOp::Eq, Written::Equal), (CompareOp::Ne, Written::NotEqual)] {
        for (name, keep) in [("swapped", [0, 1]), ("different", [0, 2])] {
            let (outcome, _) = fixture(items, "inner").judge("fits", |steps| {
                *steps = keep.map(|index| steps[index].clone()).to_vec();
                for step in steps {
                    if let Premise::Comparison { shape: Some(WrittenComparison { written: w, bound: Some(bound) }), .. } = &mut step.premise {
                        *w = written;
                        bound.op = op;
                    } else {
                        panic!("a comparison");
                    }
                }
            });
            println!("PROBE STEP integer {written:?} {name}: {}", show(&outcome));
        }
    }
}

const ROW: &str = "  invariant fits: p <= q {\n    use (c <= d);\n  }\n  return p;\n}\n";

fn requirements(items: &str) -> (super::Fixture, Vec<Step>) {
    let test = fixture(items, "inner");
    let steps = test
        .relations
        .iter()
        .filter(|record| record.site == Site::Requires)
        .filter_map(|record| {
            let found = record.new.as_ref().ok()?;
            let mut step = named_step(found, true, false, 0);
            step.spelling = format!("use of {}", record.spelling);
            if let (Premise::Named(named), Some(node)) = (&mut step.premise, &record.node) {
                named.lexical = Some(Ok((node.clone(), found.clone())));
            }
            Some(step)
        })
        .collect();
    (test, steps)
}

#[test]
fn bool_steps() {
    for (name, one, two) in [
        ("== same", "a == b", "a == b"),
        ("== swapped", "a == b", "b == a"),
        ("!= swapped", "a != b", "b != a"),
        ("== different", "a == b", "b == e"),
    ] {
        let items = format!("fn inner(p: u64, q: u64, c: u64, d: u64, a: Bool, b: Bool, e: Bool) -> r: u64 pure contract {{\n  requires {one};\n  requires {two};\n  requires c <= d;\n}} {{\n{ROW}");
        let (test, found) = requirements(&items);
        let (outcome, _) = test.judge("fits", |steps| *steps = found[..2].to_vec());
        println!("PROBE STEP Bool {name}: {}", show(&outcome));
    }
}

#[test]
fn range_steps() {
    for (name, one, two) in [
        ("== same", "x^[k] == y^[k]", "x^[k] == y^[k]"),
        ("== swapped", "x^[k] == y^[k]", "y^[k] == x^[k]"),
        ("!= swapped", "x^[k] != y^[k]", "y^[k] != x^[k]"),
        ("== different", "x^[k] == y^[k]", "y^[k] == z^[k]"),
        ("<=, >=", "x^[k] <= y^[k]", "y^[k] >= x^[k]"),
    ] {
        let items = format!("fn inner(x: &Array<u64, 4>, y: &Array<u64, 4>, z: &Array<u64, 4>, i: u64, p: u64, q: u64, c: u64, d: u64) -> r: u64 reads(x), reads(y), reads(z) contract {{\n  requires forall one(k in 0_u64..4_u64): {one};\n  requires forall two(k in 0_u64..4_u64): {two};\n  requires c <= d;\n}} {{\n{ROW}");
        let (test, found) = requirements(&items);
        let (outcome, _) = test.judge("fits", |steps| {
            *steps = found[..2].to_vec();
            for step in steps {
                if let Premise::Named(named) = &mut step.premise {
                    named.arguments = Ok(Arguments {
                        values: vec![Operand::Integer(
                            crate::semantic::kernel::relation::Linear::constant(1),
                            crate::semantic::model::CheckedType::Integer(crate::semantic::model::IntegerType::U64),
                        )],
                        checks: Vec::new(),
                    });
                }
            }
        });
        println!("PROBE STEP range {name}: {}", show(&outcome));
    }
}
