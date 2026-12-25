//! Temporary (#1974): which swapped steps the new checker judges repeats.

use super::{fixture, named_step, prf1};
use crate::semantic::kernel::certificate::{Outcome, Premise, Step};
use crate::semantic::kernel::certificate::rejection::Condition;
use crate::semantic::kernel::relation::recording::Site;
use crate::semantic::kernel::relation::{CompareOp, Written, WrittenComparison};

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
            let crate::semantic::kernel::relation::Formed::Plain(relation) = found else {
                return None;
            };
            let mut step = named_step(found, true, false, 0);
            step.spelling = format!("use of {}", record.spelling);
            step.premise = Premise::Comparison {
                relation: Ok(relation.clone()),
                shape: Some(WrittenComparison { written: Written::Equal, bound: None }),
                multiplicity: None,
                subscripts: Vec::new(),
            };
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
        for step in &found[..2] {
            println!("  FORMED {:?}", step.premise);
        }
    }
}

