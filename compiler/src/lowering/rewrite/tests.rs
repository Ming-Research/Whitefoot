//! The rewrite steps on functions built from checked source: each step's
//! output passes the validator for its phase and differs from its input
//! only as the step says.

use super::{RewriteFailure, attach, rewrite_checked, validated};
use crate::ir::compare::{IrFunctionComparison, compare_programs};
use crate::lowering::tests::with_checked;
use crate::semantic::ProgramAnalysis;
use crate::target::TargetLayout;
use crate::{
    IrAnalysisInstruction, IrFunction, IrInstruction, IrPhase, IrProof, OverlapLowering,
};

/// A function that owes a requirement, a local invariant, a subscript and a
/// postcondition at each of its two returns.
const PROOFS: &[u8] = br#"fn bounded(values: &Array<u64, 4>, i: u64) -> result: u64 reads(values) contract {
  requires i < 4_u64;
  ensures result <= i;
} {
  invariant within: i < 4_u64;
  let seen = values^[i];
  if seen == 0_u64 {
    return i;
  }
  return i;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The analysis phase of the function named `name` in `source`.
fn analysis_of(source: &[u8], name: &str) -> IrFunction {
    with_checked(source, |checked| {
        let analysis = ProgramAnalysis::of(&checked.data);
        let function = checked
            .data
            .functions
            .iter()
            .find(|function| function.name == name)
            .unwrap_or_else(|| panic!("{name} is checked"));
        analysis
            .build(function)
            .unwrap_or_else(|failure| panic!("{name}'s analysis phase builds: {failure:?}"))
    })
}

fn is_proof(instruction: &IrInstruction) -> bool {
    matches!(instruction, IrInstruction::Analysis(analysis) if analysis.is_proof())
}

#[test]
fn attaching_erases_every_proof_instruction_and_nothing_else() {
    let built = analysis_of(PROOFS, "bounded");
    let kinds = built
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(proof)) => Some(match proof {
                IrProof::Requirement { .. } => "requirement",
                IrProof::LoopInvariant { .. } => "loop invariant",
                IrProof::SourceProof(_) => "local invariant",
                IrProof::Postcondition { .. } => "postcondition",
                IrProof::Obligation { .. } => "obligation",
            }),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        kinds.into_iter().collect::<Vec<_>>(),
        vec!["local invariant", "obligation", "postcondition", "requirement"],
        "the fixture owes each kind of proof but a loop invariant"
    );

    let mut attached = built.clone();
    assert_eq!(attach(&mut attached), Ok(()));
    assert_eq!(attached.phase, IrPhase::Attached);
    assert_eq!(validated(&attached), Ok(()));
    assert_eq!(attached.analysis, built.analysis);
    assert_eq!(attached.values, built.values);
    assert_eq!(attached.blocks.len(), built.blocks.len());
    for (after, before) in attached.blocks.iter().zip(&built.blocks) {
        let kept = before
            .instructions
            .iter()
            .zip(&before.origins)
            .filter(|(instruction, _)| !is_proof(instruction))
            .collect::<Vec<_>>();
        assert_eq!(
            after.instructions.iter().zip(&after.origins).collect::<Vec<_>>(),
            kept
        );
        assert_eq!(after.instructions.len(), after.origins.len());
        assert_eq!(after.parameters, before.parameters);
        assert_eq!(after.parameter_roles, before.parameter_roles);
        assert_eq!(after.terminator, before.terminator);
    }

    assert_eq!(
        attach(&mut attached.clone()),
        Err(RewriteFailure::Phase {
            expected: IrPhase::Analysis,
            found: IrPhase::Attached,
        })
    );
}

/// One function's blocks, one instruction to a line, with the statement
/// region of each instruction and the tables that index blocks.
fn render(function: &IrFunction) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "fn {} {:?} params {:?} -> {:?} synthesis {:?}",
        function.name, function.phase, function.parameters, function.result, function.synthesis
    );
    for (index, block) in function.blocks.iter().enumerate() {
        let _ = writeln!(out, " b{index} {:?} {:?}", block.parameters, block.parameter_roles);
        for (position, instruction) in block.instructions.iter().enumerate() {
            let origin = block
                .origins
                .get(position)
                .map(|origin| format!(" @r{}", origin.statement.0))
                .unwrap_or_default();
            let _ = writeln!(out, "  {instruction:?}{origin}");
        }
        let _ = writeln!(out, "  -> {:?}", block.terminator);
    }
    for (index, region) in function.analysis.regions.iter().enumerate() {
        let _ = writeln!(
            out,
            " r{index} {:?} parent {:?} entry {} blocks {:?}",
            region.kind,
            region.parent.map(|parent| parent.0),
            region.entry.0,
            region.blocks
        );
    }
    for (index, root) in function.analysis.roots.iter().enumerate() {
        let _ = writeln!(out, " root{index} {:?} ty {}", root.key, root.ty.0);
    }
    for (index, place) in function.analysis.places.iter().enumerate() {
        let _ = writeln!(out, " place{index} {place:?}");
    }
    let _ = writeln!(
        out,
        " counted {:?} overlaps {:?} calls {:?}",
        function.counted_ranges, function.overlaps, function.source_calls
    );
    out
}

/// Prints the attached form of every named function of `source` beside
/// today's lowering of it under `overlap`, every synthesized function after,
/// each under a line `@@@ <title>`.
fn dump(label: &str, source: &[u8], names: &[&str], overlap: crate::OverlapLowering) {
    for name in names {
        let mut attached = analysis_of(source, name);
        attach(&mut attached).expect("attaches");
        println!("@@@ {label} {name} attached\n{}", render(&attached));
    }
    with_checked(source, |checked| {
        let program = crate::lowering::lower_checked(checked, overlap).expect("lowers");
        for function in program.functions() {
            if names.contains(&function.name()) || function.synthesis.is_some() {
                println!("@@@ {label} {} lowered\n{}", function.name(), render(function));
            }
        }
    });
}

const BASICS: &[u8] = br#"fn helper(value: u64) -> result: u64 pure {
  return value +wrap 1_u64;
}

fn basics(flag: Bool, limit: u64) -> result: u64 pure {
  let total = 0_u64;
  let other = 1_u64;
  if flag {
    set total = helper(value: other);
  } else {
    set other = 2_u64;
  }
  for (i in 0_u64..limit) {
    set total = total +wrap i;
  }
  loop @walk {
    if total >= limit {
      break @walk;
    }
    set total = total +wrap other;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
#[ignore = "prints the two forms for reading"]
fn dump_basics() {
    dump("basics", BASICS, &["helper", "basics"], crate::OverlapLowering::Off);
}

const BYTE_WALK: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {\n  let data = box_array_filled::<u8>(count: 64_u64, value: 97_u8);\n  let mark = 88_u8;\n  let seen = 0_u64;\n  let stop = data.inner.len;\n  let cursor = 0_u64;\n  loop @walk {\n    let done = cursor >= stop;\n    if done {\n      break @walk;\n    }\n    let byte = data.inner[cursor];\n    let newline = byte == 10_u8;\n    if newline {\n      set seen = seen +wrap 1_u64;\n    }\n    let lead = byte == mark;\n    if lead {\n      set seen = seen +wrap 2_u64;\n    }\n    set cursor = cursor +wrap 1_u64;\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n";

#[test]
#[ignore = "prints the two forms for reading"]
fn dump_byte_walk() {
    dump("walk", BYTE_WALK, &["main"], crate::OverlapLowering::Off);
}

#[test]
#[ignore = "prints the two forms for reading"]
fn dump_context_and_atomic() {
    dump(
        "context",
        include_bytes!("../../../../tests/programs/bound_context_block_end.wf"),
        &["wait_until_set", "main"],
        crate::OverlapLowering::Off,
    );
}

const CHUNKS: &[u8] = br#"fn write_work(input: &[u64], output: &[u64]) -> result: unit reads(input), writes(output) contract {
  requires input^.len <= 1024_u64;
  requires output^.len >= input^.len;
} {
  let count = input^.len;
  for (i in 0_u64..count) {
    let upper = input^[i];
    set output^[i] = upper +wrap 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
#[ignore = "prints the two forms for reading"]
fn dump_chunks() {
    dump("chunks", CHUNKS, &["write_work"], crate::OverlapLowering::On);
}

/// Rewrites `source` under `overlap` and compares it with today's lowering:
/// the program's own tables are equal, and each function named is rewritten
/// and equal, or equal under the normalizations it lists.
fn assert_rewritten_equal(source: &[u8], overlap: OverlapLowering, names: &[&str]) {
    with_checked(source, |checked| {
        let target = TargetLayout::host().expect("the host has a layout");
        let rewritten = rewrite_checked(&checked, overlap, target, None).expect("rewrites");
        let lowered = crate::lowering::lower_checked_with_layout(checked, overlap, target)
            .expect("lowers");
        let comparison = compare_programs(&lowered, &rewritten.program);
        assert_eq!(comparison.program, None, "the program tables are equal");
        for name in names {
            if let Some((_, failure)) = rewritten.failures.iter().find(|(failed, _)| failed == name) {
                panic!("{name} is not rewritten: {failure:?}");
            }
            let (_, result) = comparison
                .functions
                .iter()
                .find(|(function, _)| function == name)
                .unwrap_or_else(|| panic!("{name} is lowered"));
            match result {
                IrFunctionComparison::Equal | IrFunctionComparison::EqualUnder(_) => {}
                IrFunctionComparison::Failed(difference) => panic!("{name}: {difference}"),
            }
        }
    });
}

#[test]
fn ordinary_statements_and_loops_compare_equal_with_todays_lowering() {
    assert_rewritten_equal(BASICS, OverlapLowering::Off, &["helper", "basics", "main"]);
}
