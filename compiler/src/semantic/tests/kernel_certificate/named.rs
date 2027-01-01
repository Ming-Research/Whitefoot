//! [PRF-1, PRF-2, DER-1] named steps on the fact sources' walk: a step
//! states its fact's instance at its written values, vacuous outside the
//! fact's range; a range requirement's step reads the requirement where the
//! state holds it, so a write after it changes nothing of what the step
//! says; a type invariant's step reads the first written value as its
//! binder; a step whose fact the state holds is not derived, and every other
//! step is, even where the target is derived without it.

use std::sync::Arc;

use super::{
    Fixture, Slot, fixture, fixture_of, invariant_point, prf1, verdict, verdict_and_record,
};
use crate::NodePath;
use crate::ir::IrBlockId;
use crate::semantic::kernel::certificate::rejection::{Condition, Disposition, Rejection};
use crate::semantic::kernel::certificate::written::WrittenPremise;
use crate::semantic::kernel::certificate::{Named, Outcome, Premise, Step};
use crate::semantic::kernel::derive::Outcome as Derived;
use crate::semantic::kernel::invariant::{Subject, lift, limit::carried, part};
use crate::semantic::kernel::relation::{
    Arguments, Atom, DomainSide, FormationFailure, Formed, Linear, Operand, Read, ReadCheck,
    ReadCondition, Refusal, Relation, Root, Shared, Step as ReadStep, Version,
};
use crate::semantic::kernel::sources::payloads;
use crate::semantic::kernel::state::State;
use crate::semantic::kernel::state::facts::{ClauseName, Fact};
use crate::semantic::model::{CheckedStatement, CheckedType, IntegerType, NominalId};

/// Three range requirements chained from `a` through `b` to `c`, bounding
/// `c`, and an invariant `small` of `x <= 10` for the element of `a` at `i`,
/// with `steps` as its certificate and `between` before it. Step 1 forms
/// `up`'s instance at the read `a^[i]` and, in its second round, `mid`'s at
/// the read `b^[i]` the first formed: the chain then lacks `cap`'s link at
/// `c^[i]` [DER-1]. The body writes `c` only where `between` is written.
fn chain(between: &str, steps: &str) -> String {
    let effects = if between.is_empty() {
        "reads(a)"
    } else {
        "reads(a), writes(c)"
    };
    let certificate = if steps.is_empty() {
        ";".to_owned()
    } else {
        format!(" {{\n{steps}  }}")
    };
    format!(
        "fn touch(t: &Array<u64, 8>) -> r: unit writes(t) {{\n  set t^[0_u64] = 11_u64;\n  return unit;\n}}\n\nfn inner(a: &Array<u64, 8>, b: &Array<u64, 8>, c: &Array<u64, 8>, i: u64) -> r: u64 {effects} contract {{\n  requires i < 8_u64;\n  requires forall up(k in 0_u64..8_u64): a^[k] <= b^[k];\n  requires forall mid(k in 0_u64..8_u64): b^[k] <= c^[k];\n  requires forall cap(k in 0_u64..8_u64): c^[k] <= 10_u64;\n}} {{\n  let x = a^[i];\n{between}  invariant small: x <= 10_u64{certificate}\n  return x;\n}}\n"
    )
}

/// [PRF-2, DER-1] `use cap(i);` states the link step 1 does not form, and
/// with it the target is derived; with no certificate the target is not
/// proved.
#[test]
fn a_named_step_states_the_instance_step_1_does_not_form() {
    let open = fixture(&chain("", ""), "inner");
    assert!(
        matches!(open.invariant_outcome("small"), Derived::Open { .. }),
        "{:?}",
        open.invariant_outcome("small")
    );
    let linked = fixture(&chain("", "    use cap(i);\n"), "inner");
    assert_eq!(verdict_and_record(&linked).0, Outcome::Holds);
    // An unrelated index cannot supply the missing link at i.
    let (other, _) = linked.judge("small", |steps| at_value(steps, 9));
    assert!(matches!(other, Outcome::TargetNotDerived(_)), "{other:?}");
}

/// [GRAM-5] Each subscript is an atom, so the guard selects adjacent
/// indices. The goal reads only 0 and 3. The step supplies 1 and 2,
/// which also select the other two links of the chain [DER-1, PRF-2].
#[test]
fn a_written_pair_connects_the_first_and_fourth_sorted_elements() {
    let items = "fn inner(a: &Array<u64, 4>) -> r: u64 reads(a) contract {
  requires forall sorted(j in 0_u64..4_u64, k in 0_u64..4_u64) when j + 1_u64 == k: a^[j] <= a^[k];
} {
  let x = a^[0_u64];
  let y = a^[3_u64];
  invariant far: x <= y {
    use sorted(1_u64, 2_u64);
  }
  return x;
}
";
    let fixture = fixture(items, "inner");
    let (without, _) = fixture.judge("far", Vec::clear);
    assert!(
        matches!(without, Outcome::TargetNotDerived(_)),
        "{without:?}"
    );
    let (_, outcomes) = fixture.walked();
    assert_eq!(outcomes, [Outcome::Holds]);
    // Both values lie in range, but the guard fails for (0, 3).
    let (nonadjacent, _) = fixture.judge("far", |steps| {
        let Premise::Named(named) = &mut steps[0].premise else {
            panic!("a named step");
        };
        named.arguments = Ok(Arguments {
            values: [0, 3]
                .map(|index| {
                    Operand::Integer(
                        Linear::constant(index),
                        CheckedType::Integer(IntegerType::U64),
                    )
                })
                .to_vec(),
            checks: Vec::new(),
        });
    });
    assert!(
        matches!(nonadjacent, Outcome::TargetNotDerived(_)),
        "{nonadjacent:?}"
    );
}

/// [PRF-2, REL-6] The step and target read the same valid element. Only
/// the upper endpoint of cap excludes it. Reaching TargetNotDerived
/// requires the step to hold [PRF-1].
#[test]
fn an_instance_outside_the_range_is_vacuous() {
    let items = "fn inner(a: &Array<u64, 2>) -> r: u64 reads(a) contract {
  requires forall cap(k in 0_u64..1_u64): a^[k] <= 10_u64;
} {
  let x = a^[1_u64];
  invariant small: x <= 10_u64 {
    use cap(1_u64);
  }
  return x;
}
";
    let (outcome, slot) = verdict_and_record(&fixture(items, "inner"));
    let Outcome::TargetNotDerived(judged) = &outcome else {
        panic!("the step holds but leaves the target open: {outcome:?}");
    };
    let Slot::One(answer) = slot else {
        panic!("the walk answers the local invariant: {slot:?}");
    };
    assert!(matches!(judged.outcome, Derived::Open { .. }), "{judged:?}");
    assert_eq!(answer.outcome, judged.outcome);
    let payload = answer.payload.expect("the invariant is rejected");
    assert_eq!(payload.rule, "REL-6");
    assert_eq!(payload.place, Some(payloads::Place::LocalInvariant));
    assert_eq!(payload.disposition, payloads::Disposition::Unproved);
    assert_eq!(
        verdict(&items.replace("..1_u64", "..2_u64")),
        Outcome::Holds
    );
}

/// [PRF-2, STATE-1] the lexical lookup's instance reads the range
/// requirement where the state holds it, at the function's entry: the
/// write `touch` makes to `c` after `x` is read changes nothing of what
/// `use cap(i);` says of the entry's `c`, through which `x` is bounded.
#[test]
fn a_write_after_the_fact_leaves_its_instance_alone() {
    let between = "  touch(t: c);\n";
    let open = fixture(&chain(between, ""), "inner");
    assert!(
        matches!(open.invariant_outcome("small"), Derived::Open { .. }),
        "{:?}",
        open.invariant_outcome("small")
    );
    assert_eq!(
        verdict(&chain(between, "    use cap(i);\n")),
        Outcome::Holds
    );
}

/// [PRF-1] a named step written twice at one value states one instance:
/// the later rejects as repeated.
#[test]
fn a_repeated_named_step_rejects_at_the_later() {
    let fixture = fixture(&chain("", "    use cap(i);\n"), "inner");
    let (outcome, _) = fixture.judge("small", |steps| {
        let mut later = steps[0].clone();
        later.spelling = "use cap(i + 0_u64);".to_owned();
        steps.push(later);
    });
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Repeated {
            earlier: "use cap(i);".to_owned()
        },
        "{outcome:?}"
    );
}

/// A range requirement whose instance at `i` the target needs, and a step
/// written `step`.
fn valid(step: &str) -> String {
    format!(
        "fn inner(a: &Array<u64, 4>, i: u64) -> r: u64 reads(a) contract {{\n  requires i < 4_u64;\n  requires forall valid(j in 0_u64..4_u64): a^[j] < 4_u64;\n}} {{\n  let t = a^[i];\n  invariant bounded: t < 4_u64{step}\n  return t;\n}}\n"
    )
}

/// [PRF-1, PRF-2, DER-1] the target `t < 4` is derived with no step, step
/// 1 instantiating the requirement at the read `a^[i]`, and the basis forms
/// no instance, so a certificate for it is not redundant [DER-3]: one whose
/// step is `use valid(i);` holds, and one whose comparison step is not
/// derived rejects at that step, its target derived or not.
#[test]
fn a_comparison_step_is_derived_where_the_target_needs_none() {
    assert_eq!(
        fixture(&valid(";"), "inner").invariant_outcome("bounded"),
        Derived::Proved
    );
    assert_eq!(
        verdict(&valid(" {\n    use valid(i);\n  }")),
        Outcome::Holds
    );
    let outcome = verdict(&valid(" {\n    use (i < 3_u64);\n  }"));
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation, "{outcome:?}");
    assert_eq!(
        payload
            .derivation
            .as_ref()
            .map(|derivation| derivation.disposition),
        Some(Disposition::Unproved)
    );
}

/// A struct whose range invariant `low` bounds every cell, and a chain of
/// two range requirements from `a` through `b` to `strip`'s cells: step 1
/// forms `up`'s instance at `a^[i]` and `mid`'s at `b^[i]`, and `low`'s at
/// `strip.cells[i]` only in a third round, which it does not make [DER-1].
/// The active resolver resolves no type invariant's name in a step, so the
/// certificate's one step is replaced by the named step its test states.
const STRIP: &str = "struct Strip {\n  cells: Array<u64, 4>;\n  invariant(run): forall low(k in 0_u64..run^.cells.len): run^.cells[k] <= 9_u64;\n}\n\nfn inner(strip: Strip, other: Strip, a: &Array<u64, 4>, b: &Array<u64, 4>, i: u64) -> r: u64 reads(a) contract {\n  requires i < 4_u64;\n  requires forall up(k in 0_u64..4_u64): a^[k] <= b^[k];\n  requires forall mid(k in 0_u64..4_u64): b^[k] <= strip.cells[k];\n} {\n  let x = a^[i];\n  invariant small: x <= 9_u64 {\n    use (i < 4_u64);\n  }\n  return x;\n}\n";

/// [PRF-2, INV-2] the type lookup's instance reads the first written value
/// as the invariant's binder: `use low(strip, i);` states `strip`'s cell at
/// `i`, the link step 1 does not form, and the target is derived; `use
/// low(other, i);` states `other`'s, derived as well, and the target is not.
#[test]
fn the_type_lookup_s_instance_reads_its_first_value() {
    let items = STRIP
        .replace("other: Strip,", "other: Strip, raw: Array<u64, 4>,")
        .replace("  invariant small:", "  let built = Strip(cells: strip.cells);\n  let unknown = Strip(cells: raw);\n  invariant small:");
    let fixture = fixture(&items, "inner");
    let (outcome, _) = fixture.judge("small", |_| ());
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "without the type's instance: {outcome:?}"
    );
    let declaration = fixture
        .certificates
        .type_invariants
        .iter()
        .find(|declared| declared.name == "low")
        .expect("`low` is recorded")
        .declaration;
    let CheckedType::Nominal(nominal) = fixture.kept.function.parameters[0].ty else {
        panic!("the first parameter has a struct type");
    };
    let by_type = fixture
        .kept
        .contracts
        .type_invariant("low", declaration, nominal);
    assert!(
        matches!(by_type, Some(Ok(_))),
        "the table forms `low`: {by_type:?}"
    );
    let function = &fixture.kept.function;
    let low = |first: Root, spelling: &str| {
        let by_type = by_type.clone();
        let ty = function.parameters[0].ty;
        let spelling = spelling.to_owned();
        move |steps: &mut Vec<Step>| {
            let Premise::Comparison {
                relation: Ok(Relation::Atom(Atom::Compare(atom))),
                ..
            } = &steps[0].premise
            else {
                panic!("the written step compares `i`: {:?}", steps[0]);
            };
            let [(index, _)] = atom.terms() else {
                panic!("one read: {atom:?}");
            };
            let value = Read {
                root: first,
                ..index.clone()
            };
            let premise = Premise::Named(Named {
                name: "low".to_owned(),
                arguments: Ok(Arguments {
                    values: vec![
                        Operand::Place(
                            value,
                            ty,
                            NodePath {
                                components: vec![9, 0],
                            },
                        ),
                        Operand::Integer(
                            Linear::term(index.clone()),
                            CheckedType::Integer(IntegerType::U64),
                        ),
                    ],
                    checks: Vec::new(),
                }),
                lexical: None,
                by_type,
            });
            steps[0].spelling = spelling;
            steps[0].premise = premise;
        }
    };
    let (outcome, _) = fixture.judge("small", low(Root::Parameter(0), "use low(strip, i);"));
    assert_eq!(outcome, Outcome::Holds);
    let (outcome, _) = fixture.judge("small", low(Root::Parameter(1), "use low(other, i);"));
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "another value's instance: {outcome:?}"
    );
    // The constructed value has the same cells as strip. Its field
    // supplies the instance, with no separate requirement about built.
    let CheckedStatement::Let { binding, .. } =
        &function.body.as_ref().expect("the body of inner")[1]
    else {
        panic!("built is the second binding");
    };
    let (outcome, _) = fixture.judge("small", low(Root::Local(*binding), "use low(built, i);"));
    assert_eq!(outcome, Outcome::Holds);
    // The two binders are distinct values, but substitution produces
    // the same guarded comparison at the same cell.
    let (outcome, _) = fixture.judge("small", |steps| {
        let mut later = steps.clone();
        low(Root::Parameter(0), "use low(strip, i);")(steps);
        low(Root::Local(*binding), "use low(built, i);")(&mut later);
        steps.extend(later);
    });
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Repeated {
            earlier: "use low(strip, i);".to_owned(),
        }
    );
    // No fact bounds raw's cells. The failed construction publishes no
    // invariant, so the residual must still name the unproved instance.
    let CheckedStatement::Let { binding, .. } =
        &function.body.as_ref().expect("the body of inner")[2]
    else {
        panic!("unknown is the third binding");
    };
    let spelling = "use low(unknown, i);";
    let (outcome, _) = fixture.judge("small", low(Root::Local(*binding), spelling));
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation);
    assert_eq!(
        payload.derivation.as_ref().expect("derivation").residual,
        [spelling]
    );
}

/// A plain type invariant states its comparison at the first value.
/// Writing that comparison and then the instance repeats the first step.
#[test]
fn a_type_instance_repeats_its_comparison() {
    let (test, step) = part_fixture(false);
    let outcome = part_step(&test, &step, 0);
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Repeated {
            earlier: "use (part.value <= 9_u64);".to_owned()
        }
    );
}

/// [DER-1, PRF-1] Division by a common factor preserves the solutions
/// but changes the written literal tested for repetition.
#[test]
fn a_type_step_keeps_the_written_coefficients() {
    // Record the formation of that exact declaration and use it on the walk of a function with the
    // equivalent single bound at entry.
    let source = format!(
        "struct Part {{
  value: u64;
  invariant small(p): p.value + p.value <= 18_u64;
}}
{}",
        super::MAIN
    );
    let relations = super::Relations::start();
    let certificates = super::Certificates::start();
    super::with_semantics(source.as_bytes(), |_| ());
    let certificates = certificates.finish();
    let relations = relations.finish();
    let declared = certificates
        .type_invariants
        .iter()
        .find(|item| item.name == "small")
        .expect("small");
    let (test, mut step) = part_fixture(false);
    let Premise::Named(named) = &mut step.premise else {
        panic!("the type step");
    };
    named.by_type = certificates.type_lookup("small", Some(declared.declaration), &relations);
    assert!(matches!(named.by_type, Some(Ok(_))), "{named:?}");
    let doubled = part_step(&test, &step, 1);
    assert_eq!(
        prf1(&doubled).condition,
        Condition::Repeated {
            earlier: "use (part.value + part.value <= 18_u64);".to_owned()
        }
    );
    let single = part_step(&test, &step, 0);
    assert!(matches!(single, Outcome::TargetNotDerived(_)), "{single:?}");
}

/// [PRF-2] Substitute the element at a constant index, and compare it with the same element read
/// through a binding [STATE-3].
#[test]
fn a_type_step_can_name_an_array_element() {
    let (test, step) = part_fixture(true);
    let outcome = part_step(&test, &step, 0);
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Repeated {
            earlier: "use (first.value <= 9_u64);".to_owned()
        }
    );
}

fn part_fixture(indexed: bool) -> (super::Fixture, Step) {
    let (binding, comparisons, spelling) = if indexed {
        (
            "  let first = parts[0_u64];\n",
            "    use (first.value <= 9_u64);",
            "use small(parts[0_u64]);",
        )
    } else {
        (
            "",
            "    use (part.value <= 9_u64);\n    use (part.value + part.value <= 18_u64);",
            "use small(part);",
        )
    };
    let items = format!(
        "struct Part {{
  value: u64;
  invariant small(p): p.value <= 9_u64;
}}

fn inner(part: Part, parts: Array<Part, 2>, n: u64) -> r: u64 pure {{
{binding}  invariant target: n <= 9_u64 {{
{comparisons}
  }}
  return n;
}}
"
    );
    let test = fixture(&items, "inner");
    let declaration = test
        .certificates
        .type_invariants
        .iter()
        .find(|name| name.name == "small")
        .expect("small is recorded")
        .declaration;
    let ty = test.kept.function.parameters[0].ty;
    let CheckedType::Nominal(nominal) = ty else {
        panic!("the first parameter has a struct type");
    };
    let by_type = test
        .kept
        .contracts
        .type_invariant("small", declaration, nominal);
    assert!(matches!(by_type, Some(Ok(_))));
    let value = Read {
        root: Root::Parameter(u32::from(indexed)),
        steps: if indexed {
            vec![crate::semantic::kernel::relation::Step::Index(
                crate::semantic::kernel::relation::Shared::new(Linear::constant(0)),
            )]
        } else {
            Vec::new()
        },
        version: crate::semantic::kernel::relation::Version::AtPoint,
        domain: crate::semantic::kernel::relation::DomainSide::ProvedBefore,
    };
    let checks = if indexed {
        vec![
            ReadCheck {
                selection: value.clone(),
                condition: ReadCondition::Nonnegative,
                spelling: "0_u64 <= 0_u64".to_owned(),
            },
            ReadCheck {
                selection: value.clone(),
                condition: ReadCondition::BelowLength,
                spelling: "0_u64 < parts.len".to_owned(),
            },
        ]
    } else {
        Vec::new()
    };
    let step = Step {
        node: crate::NodePath {
            components: vec![9],
        },
        spelling: spelling.to_owned(),
        premise: Premise::Named(Named {
            name: "small".to_owned(),
            arguments: Ok(Arguments {
                values: vec![Operand::Place(
                    value,
                    ty,
                    NodePath {
                        components: vec![9, 0],
                    },
                )],
                checks,
            }),
            lexical: None,
            by_type,
        }),
    };
    (test, step)
}

/// [PRF-1, PRF-2, REL-3] A step that names a type's invariant states nothing
/// where the invariant is inactive at the instance the first value has,
/// though the function that writes the step has no type parameter. The same
/// step at an instance where the invariant is active finds its relation.
#[test]
fn a_step_naming_an_inactive_type_invariant_states_nothing() {
    let (test, step) = part_fixture(false);
    let Premise::Named(Named { arguments, .. }) = &step.premise else {
        panic!("a named step: {step:?}");
    };
    let CheckedType::Nominal(active) = test.kept.function.parameters[0].ty else {
        panic!("the first parameter has a struct type");
    };
    let mut table = test.kept.contracts.clone();
    let mut invariant = table.invariants(active)[0].clone();
    invariant.inactive = true;
    // Another instance of the struct, which no type of the source has.
    let inactive = NominalId(u32::MAX);
    table.add_invariant(inactive, invariant);
    let declaration = test
        .certificates
        .type_invariants
        .iter()
        .find(|name| name.name == "small")
        .expect("small is recorded")
        .declaration;
    let function = test.kept.function.id;
    let (_, node) = invariant_point(&test.kept, "target");
    let mut written = table
        .certificate(function, &node)
        .expect("a certificate")
        .clone();
    assert!(!written.concrete, "the function has no type parameter");
    let mut posed = |nominal: NominalId| {
        written.steps.truncate(1);
        written.steps[0].premise = WrittenPremise::Named {
            name: "small".to_owned(),
            arguments: arguments.clone(),
            lexical: None,
            first_type: Some((declaration, nominal)),
        };
        table.steps(function, &written).remove(0).premise
    };
    assert!(matches!(posed(inactive), Premise::Inactive));
    assert!(matches!(
        posed(active),
        Premise::Named(Named {
            by_type: Some(Ok(_)),
            ..
        })
    ));
}

fn part_step(test: &super::Fixture, step: &Step, comparison: usize) -> Outcome {
    let (outcome, _) = test.judge("target", |steps| {
        *steps = vec![steps[comparison].clone(), step.clone()];
    });
    outcome
}

/// The first step of `steps`, a named step, at the one value `value`.
fn at_value(steps: &mut [Step], value: i128) {
    let Premise::Named(named) = &mut steps[0].premise else {
        panic!("a named step: {:?}", steps[0]);
    };
    named.arguments = Ok(Arguments {
        values: vec![Operand::Integer(
            Linear::constant(value),
            CheckedType::Integer(IntegerType::U64),
        )],
        checks: Vec::new(),
    });
}

/// [REL-4, PRF-2] Cancelling a read from the comparison must not
/// cancel its domain, whether it occurs in a guard or in a conclusion.
#[test]
fn a_cancelled_read_still_requires_its_subscript_in_bounds() {
    for clause in [
        " when b^[k] == b^[k]: a^[k] <= 10_u64",
        ": a^[k] + b^[k] <= 10_u64 + b^[k]",
    ] {
        let items = format!(
            "fn inner(a: &Array<u64, 2>, b: &Array<u64, 1>) -> r: u64 reads(a) contract {{
  requires forall small(k in 0_u64..2_u64){clause};
}} {{
  let x = a^[1_u64];
  invariant bounded: x <= 10_u64 {{
    use small(1_u64);
  }}
  return x;
}}
"
        );
        let test = fixture(&items, "inner");
        let (alone, _) = test.judge("bounded", Vec::clear);
        assert!(
            matches!(alone, Outcome::TargetNotDerived(_)),
            "{clause}: {alone:?}"
        );
        let (_, with) = test.walked();
        assert!(
            matches!(with.as_slice(), [Outcome::TargetNotDerived(_)]),
            "{clause}: {with:?}"
        );
        assert_eq!(verdict(&items.replace("1_u64", "0_u64")), Outcome::Holds);
    }
}

/// [DER-1] The lower bound of the other summand is needed at a read
/// introduced in the first round, in the second, or by a written instance.
#[test]
fn instance_reads_have_their_integer_type_ranges() {
    for (before, after) in [
        ("a^[k] <= b^[k]", "a^[k] + b^[k] <= 10_u64"),
        ("b^[k] <= c^[k]", "b^[k] + c^[k] <= 10_u64"),
    ] {
        let items = chain("", "").replace(before, after);
        assert_eq!(
            fixture(&items, "inner").invariant_outcome("small"),
            Derived::Proved,
            "{after}"
        );
    }
    let items = chain("", "    use cap(i);\n")
        .replace(", i: u64", ", d: &Array<u64, 8>, i: u64")
        .replace("c^[k] <= 10_u64", "c^[k] + d^[k] <= 10_u64");
    assert_eq!(verdict(&items), Outcome::Holds);
}

/// [STATE-5, PRF-2] The entry proves the header's range clause. If
/// another member fails, the range clause is not available in the body.
#[test]
fn a_named_header_fact_requires_the_entire_batch() {
    let items = "fn inner(a: &Array<u64, 2>, i: u64) -> r: u64 reads(a) contract {
  requires i < 2_u64;
  requires forall small(k in 0_u64..2_u64): a^[k] <= 10_u64;
} {
  loop (
    invariant forall kept(k in 0_u64..2_u64): a^[k] <= 10_u64
  ) {
    let x = a^[i];
    invariant bounded: x <= 10_u64 {
      use kept(i);
    }
    return x;
  }
}
";
    assert_eq!(verdict(items), Outcome::Holds);
    let failed = items.replace(
        "10_u64\n  )",
        "10_u64,\n    invariant zero: i == 0_u64\n  )",
    );
    assert!(matches!(verdict(&failed), Outcome::Unsupported { .. }));
}

/// [PRF-2] The argument is the element itself at a constant index.
#[test]
fn a_named_argument_reads_an_element_at_a_constant_subscript() {
    assert_eq!(
        verdict(&valid(" {\n    use valid(a^[0_u64]);\n  }")),
        Outcome::Holds
    );
}

const QUOTIENT: &str = "fn inner(a: &Array<u64, 10>, n: u64, d: u64) -> r: u64 reads(a) contract {
  requires 1_u64 <= d;
  requires d <= 100_u64;
  requires n < 10_u64 * d;
  requires forall low(k in 0_u64..10_u64): a^[k] <= 10_u64;
} {
  let q = n / d;
  let x = a^[0_u64];
  invariant bounded: x <= 10_u64 {
    use low(a^[q]);
  }
  return x;
}
";

/// [OP-17, DER-1, PRF-1] Only the argument's subscript compares q with
/// 10. Its upper bound selects the division fact at j = 9. With n < 11*d
/// the quotient can equal 10 even though the target still follows at 0.
#[test]
fn the_subscript_of_a_named_argument_selects_the_quotient_bound() {
    let weak = verdict(&QUOTIENT.replace("10_u64 * d", "11_u64 * d"));
    let failure = prf1(&weak);
    assert_eq!(failure.step.as_deref(), Some("use low(a^[q]);"));
    assert_eq!(failure.condition, Condition::Derivation);
    let judgment = failure
        .derivation
        .as_ref()
        .expect("the argument's subscript is open");
    assert_eq!(judgment.goal, "q < a^.len");
    assert_eq!(judgment.disposition, Disposition::Unproved);
    assert_eq!(judgment.residual, ["q < a^.len"]);
    assert_eq!(verdict(QUOTIENT), Outcome::Holds);
}

/// [PRF-1, DER-1] At the target, the written instance is a fact.
/// Its range compares q with 10 even though the target compares x.
#[test]
fn a_written_instance_selects_the_quotient_bound_for_the_target() {
    let items = QUOTIENT
        .replace("a^[0_u64]", "a^[q]")
        .replace("use low(a^[q]);", "use low(q);");
    assert_eq!(verdict(&items), Outcome::Holds);
}

/// [MSR-3] The postcondition gives both a frame and a separate bound.
/// Neither alone proves both members of the caller's invariant.
#[test]
fn a_frame_keeps_the_other_conclusions_of_its_clause() {
    let items = "fn touch(a: &Array<u64, 2>) -> r: unit writes(a) contract {
  ensures forall kept(k in 0_u64..1_u64): a^[k] unchanged, a^[k] <= 10_u64;
} {
  set a^[1_u64] = 5_u64;
  return unit;
}

fn inner(a: &Array<u64, 2>) -> r: u64 writes(a) {
  let old = a^[0_u64];
  touch(a: a);
  let x = a^[0_u64];
  invariant same: x == old;
  invariant bounded: x <= 10_u64;
  return x;
}
";
    let test = fixture(items, "inner");
    for name in ["same", "bounded"] {
        assert_eq!(test.invariant_outcome(name), Derived::Proved, "{name}");
    }
}

/// [DER-1] The only subscript of this fact occurs in a guard which
/// simplifies to true. The goal's read still selects the instance.
#[test]
fn a_cancelled_guard_read_still_selects_an_instance() {
    let items = "fn inner(a: &Array<u64, 2>, n: u64) -> r: u64 reads(a) contract {
  requires forall small(k in 0_u64..1_u64) when a^[k] == a^[k]: n <= 10_u64;
} {
  let x = a^[0_u64];
  invariant bounded: n <= x + 10_u64;
  return x;
}
";
    assert_eq!(
        fixture(items, "inner").invariant_outcome("bounded"),
        Derived::Proved
    );
    let other = items.replace("a^[0_u64]", "a^[1_u64]");
    assert!(matches!(
        fixture(&other, "inner").invariant_outcome("bounded"),
        Derived::Open { .. }
    ));
}

/// A generic function whose range requirement orders the elements of an array
/// of its type parameter, and an invariant that only the requirement's
/// instance gives where `n` is positive. Each call makes one concrete
/// instance.
fn generic(call: &str) -> String {
    format!(
        "fn probe<T: copy, const n: u64>(value: T, values: &Array<T, 1>, count: u64) -> result: unit pure contract {{
  requires forall between(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count;
}} {{
  invariant enough: n <= count {{
    use (count <= count);
    use between(0_u64);
  }}
  return unit;
}}

fn caller(flag: Bool, words: &Array<u64, 1>, flags: &Array<Bool, 1>, count: u64) -> result: unit pure contract {{
  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;
}} {{
  {call}
  return unit;
}}
"
    )
}

/// `probe`'s concrete instance whose first parameter has the type `ty`.
fn instance(call: &str, ty: CheckedType) -> Fixture {
    fixture_of(&generic(call), "probe", |form| {
        form.function.parameters[0].ty == ty
    })
}

const INTEGER: &str = "probe::<u64, 5>(value: 7_u64, values: words, count: count);";
const TRUTH: &str = "probe::<Bool, 0>(value: flag, values: flags, count: count);";

/// [PRF-1, PRF-2, REL-3] at an integer type the named step states the
/// requirement's instance, which the target needs. At `Bool` the requirement
/// orders no integer, so it is inactive and the step states nothing: a target
/// that holds without it is derived, and one that does not is not derived,
/// which is a rejection and no gap of the compiler.
#[test]
fn a_step_naming_an_inactive_instance_states_nothing() {
    let integer = instance(INTEGER, CheckedType::Integer(IntegerType::U64));
    assert_eq!(integer.walked().1, [Outcome::Holds]);
    let (without, _) = integer.judge("enough", Vec::clear);
    assert!(
        matches!(without, Outcome::TargetNotDerived(_)),
        "{without:?}"
    );
    assert_eq!(
        instance(TRUTH, CheckedType::Bool).walked().1,
        [Outcome::Holds]
    );
    let unmet = TRUTH.replace("0>", "5>");
    let outcomes = instance(&unmet, CheckedType::Bool).walked().1;
    assert!(
        matches!(outcomes.as_slice(), [Outcome::TargetNotDerived(_)]),
        "{outcomes:?}"
    );
}

/// The verdict on `enough` with its comparison step recorded as a comparison of values of type `T`
/// is where `T` is no integer type: refused [REL-5]. The checker refuses such a step at the
/// symbolic instance, so no source carries it to a concrete one. `concrete` says whether the
/// judgment is a concrete instance's of a generic function.
fn with_refused_comparison(fixture: &Fixture, concrete: bool) -> Outcome {
    let (_, node) = invariant_point(&fixture.kept, "enough");
    let function = fixture.kept.function.id;
    let mut written = fixture
        .kept
        .contracts
        .certificate(function, &node)
        .expect("a certificate")
        .clone();
    assert!(
        written.concrete,
        "a concrete instance of a generic function"
    );
    written.concrete = concrete;
    let refused = FormationFailure::Refused {
        node: NodePath {
            components: vec![8, 1],
        },
        reason: Refusal::NotAnInteger,
    };
    assert!(
        matches!(written.steps[0].premise, WrittenPremise::Comparison { .. }),
        "{:?}",
        written.steps[0]
    );
    written.steps[0].premise = WrittenPremise::Comparison {
        formed: Err(refused.clone()),
        shape: Err(refused),
        subscripts: Vec::new(),
        payloads: Vec::new(),
    };
    let steps = fixture.kept.contracts.steps(function, &written);
    fixture.judge_at("enough", concrete, |own| *own = steps).0
}

/// [PRF-1, REL-3] a written comparison refused at a concrete instance is
/// inactive there and states nothing, where the instance at an integer type
/// holds with the comparison formed. The refused comparison rejects where the
/// function is judged as written, at its symbolic instance or with no type
/// parameter.
#[test]
fn a_comparison_step_inactive_at_an_instance_states_nothing() {
    let integer = instance(INTEGER, CheckedType::Integer(IntegerType::U64));
    assert_eq!(integer.walked().1, [Outcome::Holds]);
    let fixture = instance(TRUTH, CheckedType::Bool);
    assert_eq!(with_refused_comparison(&fixture, true), Outcome::Holds);
    let outcome = with_refused_comparison(&fixture, false);
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Formation,
        "{outcome:?}"
    );
}

/// A generic function with an array of its type parameter, whose elements its
/// requirement `small` bounds, and a requirement `within` over an array of
/// integers. The first step on `within` gives the target at every instance,
/// and the second writes `argument` in the place of its bound variable.
fn written_value(argument: &str) -> String {
    format!(
        "fn probe<T: copy, const n: u64>(value: T, ranks: &Array<T, 1>, words: &Array<u64, 1>, count: u64) -> result: unit pure contract {{
  requires forall small(q in 0_u64..1_u64): 0_u64 <= ranks^[q], ranks^[q] < 1_u64;
  requires forall within(q in 0_u64..1_u64): n <= words^[q], words^[q] <= count;
}} {{
  invariant enough: n <= count {{
    use within(0_u64);
    use within({argument});
  }}
  return unit;
}}

fn caller(flag: Bool, digits: &Array<u64, 1>, flags: &Array<Bool, 1>, words: &Array<u64, 1>, count: u64) -> result: unit pure contract {{
  requires forall low(q in 0_u64..1_u64): digits^[q] < 1_u64;
  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;
}} {{
  probe::<u64, 5>(value: 7_u64, ranks: digits, words: words, count: count);
  probe::<Bool, 5>(value: flag, ranks: flags, words: words, count: count);
  return unit;
}}
"
    )
}

/// The certificate's last step at the `Bool` instance of [`written_value`],
/// read as a concrete instance's or as the written body's, and the verdict on
/// the whole certificate.
fn last_step(fixture: &Fixture, concrete: bool) -> (Premise, Outcome) {
    let (_, node) = invariant_point(&fixture.kept, "enough");
    let function = fixture.kept.function.id;
    let mut written = fixture
        .kept
        .contracts
        .certificate(function, &node)
        .expect("a certificate")
        .clone();
    assert!(
        written.concrete,
        "a concrete instance of a generic function"
    );
    written.concrete = concrete;
    let steps = fixture.kept.contracts.steps(function, &written);
    let last = steps.last().expect("a last step").premise.clone();
    (
        last,
        fixture.judge_at("enough", concrete, |own| *own = steps).0,
    )
}

/// The certificate of [`written_value`] with `argument` holds at both
/// instances, its last step inactive at `Bool`. The first step states the
/// same fact and is needed, so the fact is active there. Read as the written
/// body's, the last step is no inactive one, its values forming where `forms`
/// says so, and it fails formation.
fn inactive_by_its_value(argument: &str, forms: bool) {
    let items = written_value(argument);
    let integer = fixture_of(&items, "probe", |form| {
        form.function.parameters[0].ty == CheckedType::Integer(IntegerType::U64)
    });
    assert_eq!(integer.walked().1, [Outcome::Holds]);
    let truth = fixture_of(&items, "probe", |form| {
        form.function.parameters[0].ty == CheckedType::Bool
    });
    let (step, outcome) = last_step(&truth, true);
    assert!(matches!(step, Premise::Inactive), "{step:?}\n{outcome:?}");
    assert_eq!(outcome, Outcome::Holds);
    assert_eq!(truth.walked().1, [Outcome::Holds]);
    let (without, _) = truth.judge("enough", |steps| {
        steps.remove(0);
    });
    assert!(
        matches!(without, Outcome::TargetNotDerived(_)),
        "{without:?}"
    );
    let (step, outcome) = last_step(&truth, false);
    let Premise::Named(Named {
        arguments,
        lexical: Some(Ok(_)),
        ..
    }) = &step
    else {
        panic!("the fact is formed and the step is read: {step:?}");
    };
    assert_eq!(arguments.is_ok(), forms, "{arguments:?}");
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Formation,
        "{outcome:?}"
    );
}

/// [PRF-1, REL-3] a named step is inactive at `Bool` where it writes a value
/// of the type parameter in the place of its fact's bound variable, which is
/// an integer [REL-3].
#[test]
fn a_step_writing_no_integer_for_a_bound_variable_states_nothing() {
    inactive_by_its_value("ranks^[0_u64]", true);
}

/// [PRF-1, REL-3] a named step is inactive at `Bool` where it writes a read
/// subscripted by a value of the type parameter, which does not form there.
#[test]
fn a_step_whose_written_value_does_not_form_at_an_instance_states_nothing() {
    inactive_by_its_value("words^[ranks^[0_u64]]", false);
}

/// [PRF-1, REL-3, FN-2] a named step that writes a value of type `Bool` in the place of its fact's
/// bound variable fails formation, at that value, in a generic function's written body as in a
/// nongeneric function: no type argument makes it right, so it is not inactive there.
#[test]
fn a_written_truth_value_for_a_bound_variable_rejects() {
    for generics in ["<T: copy>", ""] {
        let parameter = if generics.is_empty() {
            ""
        } else {
            "value: T, "
        };
        let source = |argument: &str| {
            format!(
                "fn probe{generics}({parameter}flag: Bool, words: &Array<u64, 1>, count: u64) -> result: unit pure contract {{\n  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;\n}} {{\n  invariant enough: 5_u64 <= count {{\n    use within(0_u64);\n    use within({argument});\n  }}\n  return unit;\n}}\n{}",
                super::MAIN
            )
        };
        assert_eq!(super::step_formation(&source("0_u64"), "enough", 2), None);
        let outcome =
            super::step_formation(&source("flag"), "enough", 2).expect("the step does not form");
        let payload = prf1(&outcome);
        assert_eq!(payload.condition, Condition::Formation, "{outcome:?}");
        assert_eq!(payload.step.as_deref(), Some("use within(flag);"));
        let step = super::step_formation(&source("flag, 0_u64"), "enough", 2)
            .expect("two values for one variable");
        assert!(
            matches!(step, Outcome::Rejected(Rejection::Prf2(_))),
            "{step:?}"
        );
    }
}

/// [PRF-1] a nongeneric function's comparison of two `Bool` values rejects:
/// its written body is its only instance.
#[test]
fn a_nongeneric_comparison_of_truth_values_rejects() {
    let source = format!(
        "fn probe(flag: Bool, count: u64) -> result: unit pure {{\n  invariant enough: 0_u64 <= count {{\n    use (flag <= flag);\n  }}\n  return unit;\n}}\n{}",
        super::MAIN
    );
    let outcome = super::step_formation(&source, "enough", 1).expect("the step does not form");
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Formation,
        "{outcome:?}"
    );
}

/// The source of a conformance case (`tests/conformance/cases`).
fn case_text(name: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases")
        .join(name);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{} reads: {error}", path.display()))
}

/// [PRF-1, DER-3] in the two share2 cases whose certificate is needed, the
/// certificate holds, and without its multiplied step the target is not
/// derived, the step that names the atomic binding left in place.
#[test]
fn the_share2_cases_need_their_multiplied_step() {
    for (name, ty) in [
        (
            "share2-pos-binding-named-only-in-needed-use-step-one-object.wf",
            CheckedType::Integer(IntegerType::U64),
        ),
        (
            "share2-pos-binding-named-only-in-needed-inactive-range-use-one-object.wf",
            CheckedType::Bool,
        ),
    ] {
        let source = case_text(name);
        let items = source
            .split("\nfn main()")
            .next()
            .expect("the items before main");
        let call = "\nfn caller(flag: Bool) -> result: u8 pure waits {\n  let answer = certify::<Bool>(value: flag, scale: 2_u64, low: 3_u64, high: 4_u64);\n  return answer;\n}\n";
        let items = if ty == CheckedType::Bool {
            format!("{items}{call}")
        } else {
            items.to_owned()
        };
        let fixture = fixture_of(&items, "certify", |form| {
            form.function.parameters[0].ty == ty
        });
        assert_eq!(fixture.walked().1, [Outcome::Holds], "{name}");
        let (without, _) = fixture.judge("ordered", |steps| {
            steps.remove(0);
        });
        assert!(
            matches!(without, Outcome::TargetNotDerived(_)),
            "{name}: {without:?}"
        );
    }
}

/// [PRF-2, REL-3] the lexical lookup also finds a range invariant of a loop header that encloses
/// the step. At `Bool` that invariant orders no integer and is inactive as a requirement is: its
/// step states nothing, a target that holds without it is derived, and one that needs it is not
/// derived. The comparison step keeps the certificate at `Bool`.
#[test]
fn a_step_naming_an_inactive_loop_invariant_states_nothing() {
    let items = |calls: &str| {
        format!(
            "fn probe<T: copy, const n: u64>(value: T, values: &Array<T, 1>, count: u64) -> result: unit pure contract {{
  requires forall between(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count;
}} {{
  loop (
    invariant forall kept(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count
  ) {{
    invariant enough: n <= count {{
      use (count <= count);
      use kept(0_u64);
    }}
    return unit;
  }}
}}

fn caller(flag: Bool, words: &Array<u64, 1>, flags: &Array<Bool, 1>, count: u64) -> result: unit pure contract {{
  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;
}} {{
  {calls}
  return unit;
}}
"
        )
    };
    let of = |call: &str, ty: CheckedType| {
        fixture_of(&items(call), "probe", |form| {
            form.function.parameters[0].ty == ty
        })
    };
    let integer = of(INTEGER, CheckedType::Integer(IntegerType::U64));
    assert_eq!(integer.walked().1, [Outcome::Holds]);
    let (without, _) = integer.judge("enough", Vec::clear);
    assert!(
        matches!(without, Outcome::TargetNotDerived(_)),
        "{without:?}"
    );
    assert_eq!(of(TRUTH, CheckedType::Bool).walked().1, [Outcome::Holds]);
    let outcomes = of(&TRUTH.replace("0>", "5>"), CheckedType::Bool).walked().1;
    assert!(
        matches!(outcomes.as_slice(), [Outcome::TargetNotDerived(_)]),
        "{outcomes:?}"
    );
}

/// [FN-2, PRF-1] a function generic in a const alone is judged once as
/// written too. Its two steps are one instance where `n` is 0, and the
/// target is decided there with no step, and neither rejects that instance;
/// the same function with 0 written in place of `n` is redundant.
#[test]
fn a_const_argument_makes_no_step_redundant_or_repeated() {
    let generic =
        "fn probe<const n: u64>(values: &Array<u64, 9>, count: u64) -> result: unit pure contract {
  requires n < 9_u64;
  requires forall between(q in 0_u64..9_u64): n <= values^[q], values^[q] <= count;
} {
  invariant enough: n <= count {
    use between(0_u64);
    use between(n);
  }
  return unit;
}
";
    let caller = "
fn caller(values: &Array<u64, 9>, count: u64) -> result: unit pure contract {
  requires forall within(q in 0_u64..9_u64): 0_u64 <= values^[q], values^[q] <= count;
} {
  probe::<0>(values: values, count: count);
  return unit;
}
";
    // The recording keeps the written body and the instance.
    for place in 0..2 {
        let seen = std::cell::Cell::new(0);
        let form = fixture_of(&format!("{generic}{caller}"), "probe", |_| {
            seen.replace(seen.get() + 1) == place
        });
        assert_eq!(form.walked().1, [Outcome::Holds], "form {place}");
    }
    let written = generic
        .replace("fn probe<const n: u64>", "fn inner")
        .replace("  requires n < 9_u64;\n", "")
        .replace("n <= ", "0_u64 <= ")
        .replace("between(n)", "between(0_u64)");
    assert_eq!(prf1(&verdict(&written)).condition, Condition::Redundant);
}

/// [PRF-2, SHARE-2] a named step may write a measure of an atomic target:
/// the target's binding names the state the statement holds, so its length
/// is a value of the state there. The step owes that this read is defined and
/// nothing of `f`, which the state holds, and the target follows from `f` at
/// `k`, which the read `a^[k]` selects.
#[test]
fn a_step_may_write_a_value_of_an_atomic_target() {
    let items = "fn inner(a: &Array<u64, 4>, k: u64) -> r: u64 reads(a) waits contract {\n  requires k < 4_u64;\n  requires forall f(q in 0_u64..4_u64): a^[q] <= 9_u64;\n} {\n  let x = a^[k];\n  let keys = key_set_new(capacity: 1_u64);\n  let store = shared_new::<KeySet>(value: move keys);\n  atomic t = &store {\n    invariant small: x <= 9_u64 {\n      use f(t^.len);\n    }\n  }\n  return x;\n}\n";
    assert_eq!(verdict(items), Outcome::Holds);
}

/// [PRF-1, PRF-2] the state holds the range requirement, so `use f(v);`
/// gives its instance to the target though no read selects one: the
/// requirement reads no element at `q`, or, with two bound variables, at one
/// of them alone. An instance outside the range asserts nothing.
#[test]
fn a_held_fact_gives_an_instance_no_read_selects() {
    let one = "fn inner(v: u64, n: u64, m: u64) -> r: u64 pure contract {
  requires v < n;
  requires forall f(q in 0_u64..n): q <= m;
} {
  invariant small: v <= m {
    use f(v);
  }
  return v;
}
";
    let two = "fn inner(a: &Array<u64, 4>, v: u64, n: u64) -> r: u64 reads(a) contract {
  requires v < n;
  requires forall f(k in 0_u64..4_u64, q in 0_u64..n): q <= a^[k];
} {
  let x = a^[1_u64];
  invariant small: v <= x {
    use f(1_u64, v);
  }
  return x;
}
";
    for items in [one, two] {
        assert_eq!(verdict(items), Outcome::Holds);
        let outside = verdict(&items.replace("requires v < n;", "requires v <= n;"));
        assert!(
            matches!(outside, Outcome::TargetNotDerived(_)),
            "{outside:?}"
        );
    }
}

/// [PRF-1, STATE-4] every path into the join holds the requirement, so the
/// join holds it under no condition.
#[test]
fn a_fact_is_held_past_a_join() {
    let items = "fn inner(v: u64, n: u64, m: u64, flag: Bool) -> r: u64 pure contract {
  requires v < n;
  requires forall f(q in 0_u64..n): q <= m;
} {
  let extra = 0_u64;
  if flag {
    set extra = 1_u64;
  }
  invariant small: v <= m {
    use f(v);
  }
  return extra;
}
";
    assert_eq!(verdict(items), Outcome::Holds);
}

/// `fact` where the join at `join` was reached by none of the arms `excluded`.
fn but_on(state: &State<'_>, join: IrBlockId, excluded: &[usize], fact: Fact) -> Fact {
    let arms = (0..state.arm_sources(join).len())
        .filter(|arm| !excluded.contains(arm))
        .collect();
    state.on_arms(join, arms, fact).expect("a condition")
}

/// [PRF-1] a range fact the lexical lookup finds, held under a join's
/// condition alone, leaves the step to its derivation, and the same fact under
/// none holds the step. The walk holds a requirement and an enclosing loop's
/// invariant on every path of the body, so the test adds the fact itself, as
/// one of another site that the step then names.
#[test]
fn a_lexical_fact_under_a_condition_leaves_its_step_to_derivation() {
    let items = "fn inner(v: u64, n: u64, m: u64, flag: Bool) -> r: u64 pure contract {
  requires v < n;
  requires forall f(q in 0_u64..n): q <= m;
} {
  let extra = 0_u64;
  if flag {
    set extra = 1_u64;
  }
  invariant small: v <= m {
    use f(v);
  }
  return extra;
}
";
    let test = fixture(items, "inner");
    let site = NodePath {
        components: vec![9],
    };
    let judged = |excluded: Vec<usize>| {
        test.judge_with(
            "small",
            false,
            |state, point| {
                let facts = state.facts(point).expect("the facts");
                let Some(Fact::Clause {
                    clause, at, roots, ..
                }) = facts.into_iter().find(|fact| {
                    matches!(
                        fact,
                        Fact::Clause {
                            name: ClauseName::Lexical(_),
                            ..
                        }
                    )
                })
                else {
                    panic!("the state holds the requirement");
                };
                let fact = Fact::Clause {
                    name: ClauseName::Lexical(site.clone()),
                    clause,
                    at,
                    roots,
                };
                let fact = if excluded.is_empty() {
                    fact
                } else {
                    but_on(state, point.block, &excluded, fact)
                };
                state.add(point, fact);
            },
            |steps| {
                let [
                    Step {
                        premise:
                            Premise::Named(Named {
                                lexical: Some(Ok((named, _))),
                                ..
                            }),
                        ..
                    },
                ] = steps.as_mut_slice()
                else {
                    panic!("one step the lexical lookup finds: {steps:?}");
                };
                *named = site.clone();
            },
        )
        .0
    };
    assert_eq!(judged(Vec::new()), Outcome::Holds);
    assert_eq!(prf1(&judged(vec![0])).condition, Condition::Derivation);
}

/// [PRF-2, STATE-3] the write replaces an element of `c`, and the instance
/// speaks of the content before it: it bounds `x`, read before the write, and
/// says nothing of `y`, read after it.
#[test]
fn a_held_fact_says_nothing_of_the_content_after_a_write() {
    let items = |bounded: &str| {
        format!(
            "fn inner(c: &Array<u64, 8>, i: u64) -> r: u64 writes(c) contract {{
  requires i < 8_u64;
  requires forall cap(k in 0_u64..8_u64): c^[k] <= 10_u64;
}} {{
  let x = c^[i];
  set c^[i] = 11_u64;
  let y = c^[i];
  invariant small: {bounded} <= 10_u64 {{
    use cap(i);
  }}
  return y;
}}
"
        )
    };
    assert_eq!(verdict(&items("x")), Outcome::Holds);
    let outcome = verdict(&items("y"));
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}

/// `Cap`'s range invariant `top` reads no element at its bound variable, so no
/// read selects an instance of it. The certificate's one step is replaced by the named step
/// its test states, as [`STRIP`]'s is.
const CAP: &str = "struct Cap {
  cells: Array<u64, 4>;
  invariant(run): forall top(k in 0_u64..4_u64): k <= run^.cells[0_u64];
}

struct Pair {
  low: Cap;
  high: Cap;
}

fn inner(cap: Cap, pair: Pair, caps: Array<Cap, 4>, i: u64, v: u64, raw: Array<u64, 4>, flag: Bool) -> r: u64 pure contract {
  requires i < 4_u64;
  requires v < 4_u64;
} {
  let m = BOUND.cells[0_u64];
  let extra = 0_u64;
  if flag {
    set extra = 1_u64;
  }
  let loose = Cap(cells: raw);
  invariant small: v <= m {
    use (i < 4_u64);
  }
  return extra;
}
";

/// The named step `use top(<first>, v);` over the fixture of [`CAP`].
fn top(test: &Fixture, first: Read) -> Step {
    let CheckedType::Nominal(nominal) = test.kept.function.parameters[0].ty else {
        panic!("the first parameter has a struct type");
    };
    let declaration = test
        .certificates
        .type_invariants
        .iter()
        .find(|declared| declared.name == "top")
        .expect("`top` is recorded")
        .declaration;
    let by_type = test
        .kept
        .contracts
        .type_invariant("top", declaration, nominal);
    assert!(
        matches!(by_type, Some(Ok(_))),
        "the table forms `top`: {by_type:?}"
    );
    let v = Read {
        root: Root::Parameter(4),
        steps: Vec::new(),
        ..first.clone()
    };
    Step {
        node: NodePath {
            components: vec![9],
        },
        spelling: "use top(first, v);".to_owned(),
        premise: Premise::Named(Named {
            name: "top".to_owned(),
            arguments: Ok(Arguments {
                values: vec![
                    Operand::Place(
                        first,
                        CheckedType::Nominal(nominal),
                        NodePath {
                            components: vec![9, 0],
                        },
                    ),
                    Operand::Integer(Linear::term(v), CheckedType::Integer(IntegerType::U64)),
                ],
                checks: Vec::new(),
            }),
            lexical: None,
            by_type,
        }),
    }
}

fn read(root: Root, steps: Vec<ReadStep>) -> Read {
    Read {
        root,
        steps,
        version: Version::AtPoint,
        domain: DomainSide::ProvedBefore,
    }
}

/// [PRF-1, PRF-2, INV-2] the state holds `top` of a parameter, and of a part
/// of one that a field or a subscript reaches, so a step naming it of that
/// value gives the instance with no derivation.
#[test]
fn a_held_type_invariant_gives_the_instance_of_a_value_or_its_part() {
    let index = ReadStep::Index(Shared::new(Linear::term(read(
        Root::Parameter(3),
        Vec::new(),
    ))));
    for (written, first) in [
        ("cap", read(Root::Parameter(0), Vec::new())),
        (
            "pair.high",
            read(Root::Parameter(1), vec![ReadStep::Field(1)]),
        ),
        ("caps[i]", read(Root::Parameter(2), vec![index])),
    ] {
        let test = fixture(&CAP.replace("BOUND", written), "inner");
        let (outcome, _) = test.judge("small", |steps| *steps = vec![top(&test, first)]);
        assert_eq!(outcome, Outcome::Holds, "{written}");
    }
}

/// [PRF-1, STATE-2] the state holds no invariant of `loose`, whose formation
/// is not proved, so a step naming it is derived, and rejects. A fact of it
/// under a join's condition leaves the step to its derivation, and the same
/// fact under none holds the step.
#[test]
fn a_step_whose_fact_is_not_held_without_a_condition_is_derived() {
    let test = fixture(&CAP.replace("BOUND", "cap"), "inner");
    let CheckedStatement::Let { binding, .. } =
        &test.kept.function.body.as_ref().expect("the body of inner")[3]
    else {
        panic!("loose is the fourth statement");
    };
    let root = Root::Local(*binding);
    let judged = |conditions: Option<&[usize]>| {
        test.judge_with(
            "small",
            false,
            |state, point| {
                let Some(excluded) = conditions else { return };
                let subject = Subject {
                    root: root.clone(),
                    version: Version::AtPoint,
                    referent: false,
                };
                let types = state.types();
                let owed = carried(
                    test.kept.function.parameters[0].ty,
                    types,
                    &test.kept.contracts,
                );
                let [owed] = owed.as_slice() else {
                    panic!("one invariant: {owed:?}");
                };
                let (Ok(Formed::Forall(declared)), Ok(Formed::Forall(clause))) =
                    (&owed.invariant.formed, lift(owed, &subject))
                else {
                    panic!("a range invariant: {owed:?}");
                };
                let fact = Fact::Clause {
                    name: ClauseName::Carried {
                        declared: Arc::new(declared.clone()),
                        part: part(owed, &subject),
                    },
                    clause,
                    at: point,
                    roots: Vec::new(),
                };
                let fact = if excluded.is_empty() {
                    fact
                } else {
                    but_on(state, point.block, excluded, fact)
                };
                state.add(point, fact);
            },
            |steps| *steps = vec![top(&test, read(root.clone(), Vec::new()))],
        )
        .0
    };
    for conditions in [None, Some(&[0_usize][..])] {
        assert_eq!(
            prf1(&judged(conditions)).condition,
            Condition::Derivation,
            "{conditions:?}"
        );
    }
    let held = judged(Some(&[]));
    assert!(matches!(held, Outcome::TargetNotDerived(_)), "{held:?}");
}
