//! [CONST-2, STATE-2] what a named constant that is no integer gives a read
//! of it, on forms the front end does not write in a relation.

use super::super::super::derive::{self, Outcome, Shortcuts};
use super::{TypeRanges, forms_of, holds, instructions, kept, return_point, with_sources_of};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrValueId};
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::State;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::model::{CheckedType, CheckedValue, IntegerType};

fn reads(form: &crate::ir::IrFunction) -> Vec<IrValueId> {
    instructions(form)
        .into_iter()
        .filter_map(|(_, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Read { result, .. }) => Some(*result),
            _ => None,
        })
        .collect()
}

fn equal(
    state: &mut State<'_>,
    at: crate::semantic::kernel::state::Point,
    left: ValueId,
    right: ValueId,
) -> bool {
    let crate::semantic::kernel::state::facts::Fact::Relation(relation) =
        holds(&[(left, 1)], Written::Equal, &[(right, 1)], 0)
    else {
        unreachable!("a comparison is a relation");
    };
    derive::judge_with(state, at, &[], &relation, Shortcuts::On)
        .expect("a judgment")
        .outcome
        == Outcome::Proved
}

/// Two reads of one float constant are one value; reads of two are not.
#[test]
fn a_float_constant_is_one_value_at_every_read() {
    let items = "const pair: Array<f64, 2> =[0.5_f64, 2.5_f64];\n\nfn probe() -> result: f64 pure {\n  let a = pair[0_u64];\n  let b = pair[0_u64];\n  let c = pair[1_u64];\n  return c;\n}\n";
    with_sources_of(
        items,
        "probe",
        &mut TypeRanges {
            outcome: Outcome::Proved,
        },
        |kept, state, _| {
            let found = reads(&kept.form);
            let values = found
                .iter()
                .map(|read| state.class(*read).expect("a class"))
                .collect::<Vec<_>>();
            assert!(values.len() >= 3, "{values:?}");
            let at = return_point(&kept.form);
            assert!(equal(state, at, values[0], values[1]));
            assert!(!equal(state, at, values[0], values[2]));
        },
    );
}

/// A read of an element's variant is the declared one where every position
/// the subscript may select holds it, and no one variant otherwise. The
/// front end admits no constant of a type with variants yet, so the test
/// gives a built form's `u8` table the type and values of `Bool`.
#[test]
fn a_constants_variant_is_the_declared_one() {
    let items = "const flags: Array<u8, 2> =[0_u8, 0_u8];\n\nfn probe(i: u64) -> result: u8 pure contract {\n  requires i < 2_u64;\n} {\n  let a = flags[1_u64];\n  let b = flags[i];\n  return b;\n}\n";
    for (held, one, any) in [
        ([true, true], Some(0), Some(0)),
        ([true, false], Some(1), None),
    ] {
        let mut forms = forms_of(items, &["probe"]);
        let form = &mut forms[0];
        let byte = CheckedType::Integer(IntegerType::U8);
        for ty in form
            .form
            .analysis
            .types
            .iter_mut()
            .chain(&mut form.elements)
        {
            if *ty == byte {
                *ty = CheckedType::Bool;
            }
        }
        for constant in &mut form.constants {
            if let CheckedValue::Array { elements, .. } = &mut constant.value {
                *elements = held.map(CheckedValue::Bool).to_vec();
            }
        }
        let form = kept(&forms, "probe");
        let mut state = form.state().expect("the state forms");
        let found = reads(&form.form)
            .into_iter()
            .map(|read| state.class(read).expect("a class"))
            .collect::<Vec<_>>();
        let mut found = found
            .into_iter()
            .filter(|value| state.type_of(*value) == Some(CheckedType::Bool))
            .collect::<Vec<_>>();
        found.dedup();
        let [a, b] = found.as_slice() else {
            panic!("two reads of the constant: {found:?}")
        };
        let at = return_point(&form.form);
        for (value, variant) in [(*a, one), (*b, any)] {
            let tag = state.tag(value).expect("a tag");
            for tried in [0, 1] {
                let crate::semantic::kernel::state::facts::Fact::Relation(relation) =
                    holds(&[(tag, 1)], Written::Equal, &[], tried)
                else {
                    unreachable!("a comparison is a relation");
                };
                let outcome = derive::judge_with(&mut state, at, &[], &relation, Shortcuts::On)
                    .expect("a judgment")
                    .outcome;
                assert_eq!(
                    outcome == Outcome::Proved,
                    variant == Some(tried),
                    "{held:?} is {tried}: {outcome:?}"
                );
            }
        }
    }
}
