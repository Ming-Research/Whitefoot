//! [PRF-1, PRF-2, DER-1] named steps on the fact sources' walk: a step
//! states its fact's instance at its written values, vacuous outside the
//! fact's range; a range requirement's step reads the requirement where the
//! state holds it, so a write after it changes nothing of what the step
//! says; a type invariant's step reads the first written value as its
//! binder; and the steps are derived even where the target is derived
//! without them.

use super::{fixture, prf1, verdict};
use crate::semantic::kernel::certificate::rejection::{Condition, Disposition};
use crate::semantic::kernel::certificate::{Named, Outcome, Premise, Step};
use crate::semantic::kernel::derive::Outcome as Derived;
use crate::semantic::kernel::relation::{Atom, Linear, Operand, Read, Relation, Root};
use crate::semantic::model::{CheckedStatement, CheckedType, IntegerType};

/// Three range requirements chained from `a` through `b` to `c`, bounding
/// `c`, and an invariant `small` of `x <= 10` for the element of `a` at `i`,
/// with `steps` as its certificate and `between` before it. Step 1 forms
/// `up`'s instance at the read `a^[i]` and, in its second round, `mid`'s at
/// the read `b^[i]` the first formed: the chain then lacks `cap`'s link at
/// `c^[i]` [DER-1]. The body writes `c` only where `between` is written.
fn chain(between: &str, steps: &str) -> String {
    let effects = if between.is_empty() { "reads(a)" } else { "reads(a), writes(c)" };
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
    assert!(matches!(open.invariant_outcome("small"), Derived::Open { .. }), "{:?}", open.invariant_outcome("small"));
    assert_eq!(verdict(&chain("", "    use cap(i);\n")), Outcome::Holds);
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
    assert!(matches!(without, Outcome::TargetNotDerived(_)), "{without:?}");
    let (_, outcomes) = fixture.walked();
    assert_eq!(outcomes, [Outcome::Holds]);
    // Both values lie in range, but the guard fails for (0, 3).
    let (nonadjacent, _) = fixture.judge("far", |steps| {
        let Premise::Named(named) = &mut steps[0].premise else {
            panic!("a named step");
        };
        named.values = Ok([0, 3]
            .map(|index| Operand::Integer(Linear::constant(index), CheckedType::Integer(IntegerType::U64)))
            .to_vec());
    });
    assert!(matches!(nonadjacent, Outcome::TargetNotDerived(_)), "{nonadjacent:?}");
}

/// [PRF-2] a range requirement's instance at a value outside its range
/// asserts nothing: the step at 9 is derived and the target is not, which
/// the local invariant rejects [REL-6].
#[test]
fn an_instance_outside_the_range_is_vacuous() {
    let fixture = fixture(&chain("", "    use cap(i);\n"), "inner");
    let (outcome, _) = fixture.judge("small", |steps| at_value(steps, 9));
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "{outcome:?}");
}

/// [PRF-2, STATE-1] the lexical lookup's instance reads the range
/// requirement where the state holds it, at the function's entry: the
/// write `touch` makes to `c` after `x` is read changes nothing of what
/// `use cap(i);` says of the entry's `c`, through which `x` is bounded.
#[test]
fn a_write_after_the_fact_leaves_its_instance_alone() {
    let between = "  touch(t: c);\n";
    let open = fixture(&chain(between, ""), "inner");
    assert!(matches!(open.invariant_outcome("small"), Derived::Open { .. }), "{:?}", open.invariant_outcome("small"));
    assert_eq!(verdict(&chain(between, "    use cap(i);\n")), Outcome::Holds);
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
/// step is `use valid(i);` holds, and one whose step is not derived rejects
/// at that step, its target derived or not.
#[test]
fn every_step_is_derived_where_the_target_needs_none() {
    assert_eq!(fixture(&valid(";"), "inner").invariant_outcome("bounded"), Derived::Proved);
    assert_eq!(verdict(&valid(" {\n    use valid(i);\n  }")), Outcome::Holds);
    let outcome = verdict(&valid(" {\n    use (i < 3_u64);\n  }"));
    let payload = prf1(&outcome);
    assert_eq!(payload.condition, Condition::Derivation, "{outcome:?}");
    assert_eq!(
        payload.derivation.as_ref().map(|derivation| derivation.disposition),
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
    let items = STRIP.replace("  invariant small:", "  let built = Strip(cells: strip.cells);\n  invariant small:");
    let fixture = fixture(&items, "inner");
    let (outcome, _) = fixture.judge("small", |_| ());
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "without the type's instance: {outcome:?}");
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
    let by_type = fixture.kept.contracts.type_invariant("low", declaration, nominal);
    assert!(matches!(by_type, Some(Ok(_))), "the table forms `low`: {by_type:?}");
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
                values: Ok(vec![
                    Operand::Place(value, ty),
                    Operand::Place(index.clone(), CheckedType::Integer(IntegerType::U64)),
                ]),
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
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "another value's instance: {outcome:?}");
    // The constructed value has the same cells as strip. Its field
    // supplies the instance, with no separate requirement about built.
    let CheckedStatement::Let { binding, .. } = &function.body.as_ref().expect("the body of inner")[1] else {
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
    assert_eq!(prf1(&outcome).condition, Condition::Repeated {
        earlier: "use low(strip, i);".to_owned(),
    });
}

/// A plain type invariant states its comparison at the first value.
/// Writing that comparison and then the instance repeats the first step.
#[test]
fn a_type_instance_repeats_its_comparison() {
    let fixture = fixture("struct Part {
  value: u64;
  invariant small(p): p.value <= 9_u64;
}

fn inner(part: Part, n: u64) -> r: u64 pure {
  invariant target: n <= 9_u64 {
    use (part.value <= 9_u64);
  }
  return n;
}
", "inner");
    let declaration = fixture
        .certificates
        .type_invariants
        .iter()
        .find(|name| name.name == "small")
        .expect("small is recorded")
        .declaration;
    let CheckedType::Nominal(nominal) = fixture.kept.function.parameters[0].ty else {
        panic!("the first parameter has a struct type");
    };
    let by_type = fixture.kept.contracts.type_invariant("small", declaration, nominal);
    assert!(matches!(by_type, Some(Ok(_))));
    let (outcome, _) = fixture.judge("target", |steps| {
        let mut later = steps[0].clone();
        let value = Read {
            root: Root::Parameter(0),
            steps: Vec::new(),
            version: crate::semantic::kernel::relation::Version::AtPoint,
            domain: crate::semantic::kernel::relation::DomainSide::ProvedBefore,
        };
        later.spelling = "use small(part);".to_owned();
        later.premise = Premise::Named(Named {
            name: "small".to_owned(),
            values: Ok(vec![Operand::Place(value, fixture.kept.function.parameters[0].ty)]),
            lexical: None,
            by_type,
        });
        steps.push(later);
    });
    assert_eq!(prf1(&outcome).condition, Condition::Repeated {
        earlier: "use (part.value <= 9_u64);".to_owned()
    });
}

/// The first step of `steps`, a named step, at the one value `value`.
fn at_value(steps: &mut [Step], value: i128) {
    let Premise::Named(named) = &mut steps[0].premise else {
        panic!("a named step: {:?}", steps[0]);
    };
    named.values = Ok(vec![Operand::Integer(
        Linear::constant(value),
        CheckedType::Integer(IntegerType::U64),
    )]);
}
