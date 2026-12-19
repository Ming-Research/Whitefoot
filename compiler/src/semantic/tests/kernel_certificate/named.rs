//! [PRF-1, PRF-2, DER-1] named steps on the fact sources' walk: a step
//! states its fact's instance at its written values, vacuous outside the
//! fact's range; a range requirement's step reads the requirement where the
//! state holds it, so a write after it changes nothing of what the step
//! says; a type invariant's step reads the first written value; and the
//! steps are derived even where the target is derived without them.

use super::{fixture, prf1, verdict};
use crate::semantic::kernel::certificate::rejection::{Condition, Disposition};
use crate::semantic::kernel::certificate::{Outcome, Premise, Step};
use crate::semantic::kernel::derive::Outcome as Derived;
use crate::semantic::kernel::relation::{Linear, Operand};
use crate::semantic::model::{CheckedType, IntegerType};

/// A sorted array: each element at most the next, and an invariant `far`
/// of `x <= y` for the elements 0 and 5 read before `between`, with
/// `steps` as its certificate. Step 1 forms instances at `a^[0]`, `a^[5]`
/// and, in its second round, at the reads the first formed: the chain
/// from 0 to 5 then lacks the link at 2 [DER-1].
fn sorted(between: &str, steps: &str) -> String {
    let certificate = if steps.is_empty() {
        ";".to_owned()
    } else {
        format!(" {{\n{steps}  }}")
    };
    format!(
        "fn touch(b: &Array<u64, 8>) -> r: unit writes(b) {{\n  set b^[0_u64] = 1_u64;\n  return unit;\n}}\n\nfn inner(a: &Array<u64, 8>) -> r: u64 writes(a) contract {{\n  requires forall sorted(j in 0_u64..7_u64): a^[j] <= a^[j + 1_u64];\n}} {{\n  let x = a^[0_u64];\n  let y = a^[5_u64];\n{between}  invariant far: x <= y{certificate}\n  return x;\n}}\n"
    )
}

/// [PRF-2, DER-1] `use sorted(2);` states the link step 1 does not form,
/// and with it the target is derived; with no certificate the target is
/// not proved.
#[test]
fn a_named_step_states_the_instance_step_1_does_not_form() {
    let open = fixture(&sorted("", ""), "inner");
    assert!(matches!(open.invariant_outcome("far"), Derived::Open { .. }), "{:?}", open.invariant_outcome("far"));
    assert_eq!(verdict(&sorted("", "    use sorted(2_u64);\n")), Outcome::Holds);
}

/// [PRF-2] a range requirement's instance at a value outside its range
/// asserts nothing: the step at 9 is derived and the target is not, which
/// the local invariant rejects [REL-6].
#[test]
fn an_instance_outside_the_range_is_vacuous() {
    let fixture = fixture(&sorted("", "    use sorted(2_u64);\n"), "inner");
    let (outcome, _) = fixture.judge("far", |steps| at_value(steps, 9));
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "{outcome:?}");
}

/// [PRF-2, STATE-1] the lexical lookup's instance reads the range
/// requirement where the state holds it, at the function's entry: the
/// write `touch` makes to `a` after `x` and `y` are read changes nothing of
/// what `use sorted(2);` says of them.
#[test]
fn a_write_after_the_fact_leaves_its_instance_alone() {
    let between = "  touch(b: a);\n";
    let open = fixture(&sorted(between, ""), "inner");
    assert!(matches!(open.invariant_outcome("far"), Derived::Open { .. }), "{:?}", open.invariant_outcome("far"));
    assert_eq!(verdict(&sorted(between, "    use sorted(2_u64);\n")), Outcome::Holds);
}

/// [PRF-1] a named step written twice at one value states one instance:
/// the later rejects as repeated.
#[test]
fn a_repeated_named_step_rejects_at_the_later() {
    let fixture = fixture(&sorted("", "    use sorted(2_u64);\n"), "inner");
    let (outcome, _) = fixture.judge("far", |steps| {
        let mut later = steps[0].clone();
        later.spelling = "use sorted(2_u64 + 0_u64);".to_owned();
        steps.push(later);
    });
    assert_eq!(
        prf1(&outcome).condition,
        Condition::Repeated {
            earlier: "use sorted(2_u64);".to_owned()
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

/// A struct whose range invariant bounds every cell, and a function that
/// reads a cell of `strip`, a parameter, or of the result of a call.
fn strip(read: &str) -> String {
    format!(
        "struct Strip {{\n  cells: Array<u64, 4>;\n  invariant(run): forall low(k in 0_u64..run^.cells.len): run^.cells[k] <= 9_u64;\n}}\n\nfn made(strip: Strip) -> out: Strip pure {{\n  return strip;\n}}\n\nfn inner(strip: Strip, i: u64) -> r: u64 pure contract {{\n  requires i < 4_u64;\n}} {{\n{read}  let cell = s.cells[i];\n  invariant small: cell <= 9_u64 {{\n    use low(s, i);\n  }}\n  return cell;\n}}\n"
    )
}

/// [PRF-2, FN-2] the type lookup's instance reads the first written value,
/// a parameter or a call's result, as the invariant's binder: the step
/// `use low(s, i);` is derived and the certificate holds.
#[test]
fn the_type_lookup_s_instance_reads_its_first_value() {
    assert_eq!(verdict(&strip("  let s = strip;\n")), Outcome::Holds);
    assert_eq!(verdict(&strip("  let s = made(strip: strip);\n")), Outcome::Holds);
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
