//! What lowering does with a table [PAR-1, PAR-2] of a kind the checker never gives: a run over a
//! statement form whose storage ends nothing describes, and a permitted loop no split describes.

use super::*;
use crate::semantic::overlap::Split;
use crate::semantic::tests::overlap::{TAKEN_BETWEEN, as_one_run, pair_with};

/// The first call of `pair` borrows storage in `owner` that its row does not
/// read, and the statement after it takes `owner` apart. Handed in as one run
/// whose known ends are all apart, the three form no group over it; the same
/// run with a plain `let` there does.
#[test]
fn a_run_over_a_statement_with_no_described_ends_forms_no_group() {
    for (between, grouped) in [("let beside = seed;", true), (TAKEN_BETWEEN, false)] {
        with_checked(pair_with(between).as_bytes(), |mut checked| {
            let table = as_one_run(&checked, "pair", 1, true);
            checked.data.overlap = table;
            let program = lower_checked(checked, OverlapLowering::On).expect("the run lowers");
            let pair = function(&program, "pair");
            let groups = pair
                .overlaps()
                .iter()
                .map(|group| group.members.len())
                .collect::<Vec<_>>();
            assert_eq!(groups, if grouped { vec![2] } else { vec![] }, "{between}");
            crate::emit_llvm(&program).expect("the run emits");
        });
    }
}

/// A permitted loop no split describes stays one loop in order, and the ledger
/// says so in one line; the same loop with its split is split.
#[test]
fn a_permitted_loop_no_split_describes_is_lowered_in_order() {
    let source = br#"fn total(n: u64) -> result: u64 pure {
  let sum = 0_u64;
  for (i in 0_u64..n) {
    set sum = sum +wrap i;
  }
  return sum;
}

fn main() -> status: std::process::ExitStatus pure {
  let sum = total(n: 400000_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;
    for undescribed in [false, true] {
        with_checked(source, |mut checked| {
            if undescribed {
                let mut loops = checked
                    .data
                    .overlap
                    .functions
                    .iter_mut()
                    .flat_map(|function| &mut function.loops);
                let counted = loops.next().expect("the loop is permitted");
                counted.split = Split::Undescribed;
                assert!(loops.next().is_none(), "the program has one loop");
            }
            let program = lower_checked(checked, OverlapLowering::On).expect("the loop lowers");
            let split = program
                .functions()
                .iter()
                .flat_map(IrFunction::blocks)
                .flat_map(IrBlock::instructions)
                .any(|instruction| {
                    matches!(
                        instruction,
                        IrInstruction::Define {
                            operation: IrOperation::LoopSplit { .. },
                            ..
                        }
                    )
                });
            assert_eq!(split, !undescribed);
            let lines = program
                .actualization_ledger()
                .iter()
                .filter(|line| line.starts_with("PAR split"))
                .collect::<Vec<_>>();
            assert_eq!(lines.len(), 1, "{lines:?}");
            assert_eq!(
                lines[0].ends_with("declined: the body updates storage its iterations share in no form a split recombines"),
                undescribed,
                "{lines:?}"
            );
            crate::emit_llvm(&program).expect("the loop emits");
        });
    }
}
