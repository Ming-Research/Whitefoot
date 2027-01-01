//! The rewrite steps on functions built from checked source: each step's
//! output passes the validator for its phase and differs from its input
//! only as the step says.

mod added_reads;

use super::expand::Layout;
use super::{RewriteFailure, RewriteStop, Storages, attach, expand, rewrite_checked, validated};
use crate::lowering::tests::{NEUTRAL_MIDDLE, OVERLAP_MODES, byte_walk_source, with_checked};
use crate::semantic::tests::shared_references::{field_steps, field_types};
use crate::semantic::{ProgramAnalysis, counted};
use crate::target::TargetLayout;
use crate::{IrAnalysisInstruction, IrFunction, IrInstruction, IrPhase, IrProof, OverlapLowering};

/// A function that owes a requirement, a local invariant, a subscript and a
/// postcondition at each of its two returns.
const PROOFS: &[u8] =
    br#"fn bounded(values: &Array<u64, 4>, i: u64) -> result: u64 reads(values) contract {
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

/// An atomic statement one arm of whose block writes the state it holds.
const HELD: &[u8] = br#"fn raise(cell: Shared<u64>, up: Bool) -> r: u64 pure waits {
  atomic value = &cell {
    if up {
      set value^ = 7_u64;
    }
    return value^;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [SHARE-2] the storage an atomic statement holds is reached by the address
/// its binding holds once the function is attached: the hold gives the
/// binding its content, no borrow or rebinding follows it, and the join after
/// a write of that storage carries no content of it.
#[test]
fn attaching_gives_an_atomic_binding_the_address_of_its_state() {
    let mut function = analysis_of(HELD, "raise");
    let storage = |function: &IrFunction, root: crate::IrRootId| {
        matches!(
            function.analysis.roots[root.index()].key,
            crate::IrRootKey::Storage(_)
        )
    };
    let holds = |function: &IrFunction| {
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, .. }) => Some(*root),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let carried = |function: &IrFunction, held: crate::IrRootId| {
        function
            .blocks
            .iter()
            .flat_map(|block| &block.parameter_roles)
            .filter(|role| role.of == crate::IrParameterOf::Content(held))
            .count()
    };
    let [held] = holds(&function)[..] else {
        panic!("one hold");
    };
    assert!(storage(&function, held));
    assert_eq!(
        carried(&function, held),
        1,
        "the join after the write carries the state"
    );
    let count = |function: &IrFunction| {
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter(|instruction| !is_proof(instruction))
            .count()
    };
    let before = count(&function);
    assert_eq!(attach(&mut function), Ok(()));
    assert_eq!(validated(&function), Ok(()));
    let [binding] = holds(&function)[..] else {
        panic!("one hold");
    };
    assert!(!storage(&function, binding));
    assert_eq!(carried(&function, held), 0);
    assert_eq!(
        count(&function),
        before - 2,
        "the borrow and the rebinding are erased"
    );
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
                IrProof::Separation { .. } => "separation",
            }),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        kinds.into_iter().collect::<Vec<_>>(),
        vec![
            "local invariant",
            "obligation",
            "postcondition",
            "requirement"
        ],
        "the fixture owes each kind of proof but a loop invariant"
    );

    let mut attached = built.clone();
    assert_eq!(attach(&mut attached), Ok(()));
    assert_eq!(attached.phase, IrPhase::Attached);
    assert_eq!(validated(&attached), Ok(()));
    // The loops' inputs and the exits' returns say where a proof is owed.
    let mut tables = built.analysis.clone();
    assert!(!tables.returns.is_empty(), "the fixture returns");
    tables.loops.clear();
    tables.returns.clear();
    assert_eq!(attached.analysis, tables);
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
            after
                .instructions
                .iter()
                .zip(&after.origins)
                .collect::<Vec<_>>(),
            kept
        );
        assert_eq!(after.instructions.len(), after.origins.len());
        assert_eq!(after.parameters, before.parameters);
        assert_eq!(after.parameter_roles, before.parameter_roles);
        assert_eq!(after.terminator, before.terminator);
    }

    assert_eq!(
        attach(&mut attached.clone()),
        Err(RewriteFailure::Stop(RewriteStop::Phase {
            expected: IrPhase::Analysis,
            found: IrPhase::Attached,
        }))
    );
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

/// A byte-walk loop the expanding step probes, with a literal and a binding
/// for needles.
fn byte_walk() -> Vec<u8> {
    byte_walk_source(NEUTRAL_MIDDLE, "1_u64")
}

#[test]
fn a_byte_walk_header_probes_and_steps_past_the_iterations_it_skips() {
    use crate::{IrIntegerOperation, IrOperation, IrProbeNeedle, IrStep, IrTerminator};
    let expanded = expanded_of(&byte_walk(), "main");
    assert_eq!(expanded.phase, IrPhase::Expanded);
    assert_eq!(validated(&expanded), Ok(()));
    let probes = expanded
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(index, block)| {
            block
                .instructions
                .iter()
                .map(move |instruction| (index, instruction))
        })
        .filter_map(|(index, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::ByteProbe {
                result,
                run,
                index: read,
                needles,
                ..
            }) => Some((index, *result, *run, *read, needles.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(header, skip, run, read, needles)] = probes.as_slice() else {
        panic!("one loop probes: {probes:?}");
    };
    assert!(
        matches!(
            needles.as_slice(),
            [IrProbeNeedle::Byte(10), IrProbeNeedle::Value(_)]
        ),
        "the newline literal, then the binding `mark`: {needles:?}"
    );
    let run = &expanded.analysis.places[run.index()];
    assert_eq!(
        run.steps,
        vec![IrStep::Deref],
        "the probe reads the run `data.inner`"
    );
    assert!(
        !expanded.blocks[*header].parameters.is_empty(),
        "the probe starts the loop header"
    );
    let IrTerminator::Match { targets, .. } = &expanded.blocks[*header].terminator else {
        panic!("the probe decides");
    };
    let [advance, scalar] = targets.as_slice() else {
        panic!("two ways out of the probe");
    };
    assert_eq!((advance.tag, scalar.tag), (1, 0));
    let advance = &expanded.blocks[advance.block.index()];
    assert!(
        matches!(
            advance.instructions.as_slice(),
            [
                IrInstruction::Define {
                    operation: IrOperation::Integer {
                        operation: IrIntegerOperation::AddWrap,
                        arguments,
                        ..
                    },
                    ..
                },
                IrInstruction::Analysis(IrAnalysisInstruction::Write { declares: false, .. }),
            ] if arguments[..] == [*read, *skip]
        ),
        "the induction binding steps past the skipped iterations: {:?}",
        advance.instructions
    );
    assert!(
        matches!(advance.terminator, IrTerminator::Jump { target, .. } if target.index() == *header),
        "and the loop goes round again"
    );
    let scalar = &expanded.blocks[scalar.block.index()];
    assert!(
        scalar.instructions.iter().any(|instruction| matches!(
            instruction,
            IrInstruction::Define {
                operation: IrOperation::Integer {
                    operation: IrIntegerOperation::GreaterEqual,
                    ..
                },
                ..
            }
        )),
        "the rest of the header, the exit test, runs when nothing is skipped"
    );
    assert!(matches!(scalar.terminator, IrTerminator::Match { .. }));
}

/// The first walk is probed and the others are lowered as ordinary loops:
/// one writes on the path no needle guards, one steps by two, and one
/// compares with a needle declared inside the loop.
#[test]
fn byte_walks_are_rewritten_whether_or_not_they_probe() {
    let inner_needle = "    let inner_mark = 88_u8;\n    let lead = byte == inner_mark;\n    if lead {\n      set seen = seen +wrap 2_u64;\n    }\n";
    for (label, source) in [
        ("probed", byte_walk()),
        (
            "an effect on the quiet path",
            byte_walk_source(
                &format!("{NEUTRAL_MIDDLE}    set seen = seen +wrap 1_u64;\n"),
                "1_u64",
            ),
        ),
        ("a step of two", byte_walk_source(NEUTRAL_MIDDLE, "2_u64")),
        (
            "a needle declared inside",
            byte_walk_source(inner_needle, "1_u64"),
        ),
    ] {
        println!("{label}");
        assert_rewritten(&source, &["main"]);
    }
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

/// A reduction over 32 parameters that every iteration reads, so that its
/// chunk's frame cannot fit the lane even with only the captures it uses.
fn wide_reduction() -> Vec<u8> {
    use std::fmt::Write as _;
    let parameters = (0..32)
        .map(|index| format!("a{index}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut body = String::from("    let bias1 = a0 +wrap a1;\n");
    for index in 2..32 {
        let _ = writeln!(
            body,
            "    let bias{index} = bias{} +wrap a{index};",
            index - 1
        );
    }
    format!(
        "fn folded({parameters}) -> result: u64 pure {{\n  let total = 0_u64;\n  for @items (i in 0_u64..2_u64) {{\n{body}    set total = total +wrap bias31;\n  }}\n  return total;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
    .into_bytes()
}

/// The placeholder each split loop leaves in its function, with the
/// captures it names.
fn loop_splits(function: &IrFunction) -> Vec<(u32, usize, bool)> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::LoopSplit {
                chunk,
                captures,
                accumulator,
                ..
            }) => Some((*chunk, captures.len(), accumulator.is_some())),
            _ => None,
        })
        .collect()
}

/// Both a loop whose chunk will be kept and one whose chunk will be refused
/// are outlined: the refusal reads target types, which this step does not
/// have yet. The third loop's function interns no unit type of its own, which
/// its placeholder's result takes.
#[test]
fn a_permitted_counted_loop_is_outlined_into_a_chunk_behind_a_placeholder() {
    use crate::{IrSynthesis, IrTerminator};
    for (source, name, captures, reduction) in [
        (CHUNKS.to_vec(), "write_work", 3, false),
        (wide_reduction(), "folded", 32, true),
        (
            include_bytes!("../../../../tests/conformance/cases/x-requires-output-capacity-run.wf")
                .to_vec(),
            "copy_bytes",
            3,
            false,
        ),
    ] {
        let (parent, layout) = expanded_with(&source, name, OverlapLowering::On);
        assert_eq!(validated(&parent), Ok(()), "{name}");
        assert_eq!(
            loop_splits(&parent),
            vec![(0, captures, reduction)],
            "{name}: every binding in scope is captured"
        );
        assert!(
            layout.counted.is_empty(),
            "{name}: the loop left the function"
        );
        assert_eq!(layout.order.len(), parent.blocks.len());
        let [chunk] = layout.chunks.as_slice() else {
            panic!("{name}: one chunk");
        };
        assert_eq!(
            matches!(
                chunk.actualization,
                crate::semantic::LoopActualization::Reduction { .. }
            ),
            reduction
        );
        let function = &chunk.function;
        assert_eq!(function.phase, IrPhase::Expanded);
        assert_eq!(function.synthesis, Some(IrSynthesis::Chunk));
        assert_eq!(validated(function), Ok(()), "{name}'s chunk");
        assert_eq!(function.parameters.len(), 3, "seed, lower and upper");
        let entries = function.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { .. })
                )
            })
            .count();
        assert!(entries >= captures, "{name}: each capture comes in");
        assert!(
            matches!(&function.blocks[0].terminator, IrTerminator::Jump { target, .. } if target.index() == 1),
            "{name}: the chunk enters its loop"
        );
        let [counted] = chunk.layout.counted.as_slice() else {
            panic!("{name}: the chunk is one counted loop");
        };
        assert_eq!(counted.blocks, 1..function.blocks.len());
        assert_eq!(
            (counted.lower, counted.upper),
            (function.parameters[1].0, function.parameters[2].0)
        );
        let IrTerminator::Return { value, .. } =
            &function.blocks[counted.continuation.index()].terminator
        else {
            panic!("{name}: the chunk's exit returns");
        };
        assert_eq!(
            *value == function.parameters[0].0,
            !reduction,
            "{name}: a map gives back its seed, a reduction its accumulator"
        );
    }
}

/// A write and a read through one reference, and a `main` beside them.
const CELLS: &str = "fn put(cell: &u64, value: u64) -> result: unit writes(cell) {
  set cell^ = value;
  return unit;
}

fn look(cell: &u64) -> result: u64 reads(cell) {
  return cell^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Whether each borrow the chunks of `layout` form may be written through,
/// in order, those of a chunk before those of the chunks in it.
fn chunk_borrows(layout: &Layout) -> Vec<bool> {
    let mut found = Vec::new();
    for chunk in &layout.chunks {
        let instructions = chunk
            .function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions);
        found.extend(instructions.filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Borrow { writable, .. }) => *writable,
            _ => None,
        }));
        found.extend(chunk_borrows(&chunk.layout));
    }
    found
}

/// A reference joined at each level of a descent names twice as many places at each. Whether a
/// split loop writes what it borrows through one is asked on the graph that holds them, so the step
/// lists none of their paths, and what it compares grows with the levels: where the loop writes
/// through the borrow, where it only reads through it and writes outside the descent, and where it
/// writes beside it at the descent's end. The last stops at four levels.
#[test]
fn a_split_loop_lists_no_path_of_a_joined_reference() {
    const WRITTEN: &str = "    put(cell: &q0^[i], value: i);\n";
    const READ: &str = "    let from = &q0^[i];\n    let seen = look(cell: from);\n    put(cell: &whole^.side[i], value: seen);\n";
    const BESIDE: &str = "    let from = &q0^.source[i];\n    let seen = look(cell: from);\n    put(cell: &q0^.target[i], value: seen);\n";
    for (name, leaf, body, borrows, most) in [
        ("written", "Array<u64, 4>", WRITTEN, &[true][..], 6),
        ("read", "Array<u64, 4>", READ, &[false, true], 6),
        ("beside", "Leaf", BESIDE, &[false, true], 4),
    ] {
        for levels in [1, 2, 4, 6].into_iter().filter(|levels| *levels <= most) {
            let (types, steps) = (field_types(levels, leaf), field_steps(levels, "q"));
            let source = format!(
                "struct Leaf {{\n  source: Array<u64, 4>;\n  target: Array<u64, 4>;\n}}\n\n{types}struct Whole {{\n  tree: T{levels};\n  side: Array<u64, 4>;\n}}\n\nfn descents(whole: &Whole, n: u64) -> result: unit writes(whole) {{\n  let q{levels} = &whole^.tree;\n{steps}  for (i in 0_u64..4_u64) {{\n{body}  }}\n  return unit;\n}}\n\n{CELLS}"
            );
            let (_, layout, work) =
                expanded_counting(source.as_bytes(), "descents", OverlapLowering::On);
            assert_eq!(chunk_borrows(&layout), borrows, "{name}, {levels} levels");
            assert_eq!(
                (work.handed_over, work.own),
                (0, 0),
                "{name}, {levels} levels: a path is listed"
            );
            assert!(
                0 < work.pairs && work.pairs <= 32 * (levels + 1),
                "{name}, {levels} levels: {work:?}"
            );
        }
    }
}

/// Split loops that name an entry of a storage and write one by its own path:
/// of two rows told apart by literal indices, of one row, of one array, and in
/// a loop inside the loop. The function's row lets each named reference be
/// written through, so only what the loop writes says it is not. Where both
/// are one entry the loop does not read through the reference, for then it
/// has no permission.
const GRIDS: &str = "struct Grids {
  source: Array<Array<u64, 4>, 2>;
  target: Array<Array<u64, 4>, 2>;
}

fn other_row(grid: &Array<Array<u64, 4>, 2>) -> result: unit writes(grid) {
  for (i in 0_u64..4_u64) {
    let from = &grid^[0_u64][i];
    let seen = look(cell: from);
    put(cell: &grid^[1_u64][i], value: seen);
  }
  return unit;
}

fn same_row(grid: &Array<Array<u64, 4>, 2>) -> result: unit writes(grid) {
  for (i in 0_u64..4_u64) {
    let from = &grid^[1_u64][i];
    put(cell: &grid^[1_u64][i], value: i);
  }
  return unit;
}

fn named(cells: &Array<u64, 4>) -> result: unit writes(cells) {
  for (i in 0_u64..4_u64) {
    let from = &cells^[i];
    put(cell: &cells^[i], value: i);
  }
  return unit;
}

fn inside(grids: &Grids) -> result: unit writes(grids) {
  for (i in 0_u64..2_u64) {
    for (j in 0_u64..4_u64) {
      let from = &grids^.source[i][j];
      let seen = look(cell: from);
      put(cell: &grids^.target[i][j], value: seen);
    }
  }
  return unit;
}

";

/// [PAR-2, REF-2] a chunk keeps a borrow writable exactly where the loop
/// writes the entry it names, by whichever path, a call in a loop inside it
/// included; one it only reads through is not.
#[test]
fn a_chunk_borrows_for_writing_only_what_its_loop_writes() {
    let source = format!("{GRIDS}{CELLS}");
    for (name, borrows) in [
        ("other_row", [false, true]),
        ("same_row", [true, true]),
        ("named", [true, true]),
        ("inside", [false, true]),
    ] {
        let (_, layout) = expanded_with(source.as_bytes(), name, OverlapLowering::On);
        assert_eq!(layout.chunks.len(), 1, "{name}: the loop is split");
        assert_eq!(chunk_borrows(&layout), borrows, "{name}");
    }
}

/// A reduction over `count` parameters, of which every iteration reads one.
fn fitting_reduction(count: usize) -> Vec<u8> {
    let parameters = (0..count)
        .map(|index| format!("a{index}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "fn folded({parameters}) -> result: u64 pure {{\n  let total = 0_u64;\n  for @items (i in 0_u64..2_u64) {{\n    set total = total +wrap a0;\n  }}\n  return total;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
    .into_bytes()
}

fn assert_split_helpers(program: &crate::IrProgram, name: &str) {
    for helper in [
        format!("_par_split_{name}.0"),
        format!("_par_chunk_{name}.1"),
    ] {
        assert!(
            program
                .functions()
                .iter()
                .any(|function| function.name() == helper),
            "{helper} is rewritten"
        );
    }
}

/// One reduction fits with every capture. The other fits only with the
/// captures its chunk uses.
#[test]
fn kept_range_splits_are_rewritten() {
    for captures in [27, 28] {
        let program = assert_rewritten(&fitting_reduction(captures), &["folded"]);
        assert_split_helpers(&program, "folded");
    }
}

/// Borrowing the box outside the loop puts it in a slot. The chunk
/// reconstructs the slot at entry, then loses it when the frame is pruned.
fn reduction_with_unused_slot(source: Vec<u8>) -> crate::IrProgram {
    let folded = String::from_utf8(source).unwrap().replace(
        "let total = 0_u64;",
        "let cell = box_new::<u64>(value: 0_u64);\n  let total = peek_box(cell: &cell);",
    );
    let source = format!(
        "fn peek_box(cell: &Box<u64>) -> result: u64 reads(cell) {{\n  return cell^.inner;\n}}\n\n{folded}"
    );
    rewritten(source.as_bytes(), OverlapLowering::On)
}

#[test]
fn pruning_a_box_slot_keeps_the_chunk_sources_aligned() {
    let program = reduction_with_unused_slot(fitting_reduction(28));
    let chunk = program
        .functions()
        .iter()
        .find(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
        .expect("the pruned frame fits");
    let entry = &chunk.blocks[0];
    assert!(entry.instructions.is_empty(), "the unused address is gone");
    assert_eq!(entry.sources.len(), entry.instructions.len());
}

#[test]
fn a_refused_split_returns_the_pruned_sources_to_the_parent() {
    let program = reduction_with_unused_slot(wide_reduction());
    assert!(
        program
            .actualization
            .iter()
            .any(|line| line.contains("folded") && line.contains("declined:"))
    );
    let parent = program
        .functions()
        .iter()
        .find(|function| function.name() == "folded")
        .unwrap();
    for block in &parent.blocks {
        assert_eq!(block.sources.len(), block.instructions.len());
    }
}

/// Two reductions over a read-only range parameter: one split where the
/// function begins, whose chunk takes the parameter as read-only, and one
/// after an `if`, past whose join the binding is held in a join parameter,
/// so its chunk does not.
const REFERENCE_SPLITS: &[u8] = br#"fn summed(values: &[u64]) -> result: u64 reads(values) {
  let total = 0_u64;
  let length = values^.len;
  for @items (i in 0_u64..length) {
    let item = values^[i];
    set total = total +wrap item;
  }
  return total;
}

fn biased(values: &[u64], bias: u64) -> result: u64 reads(values) {
  let total = 0_u64;
  if bias > 3_u64 {
    set total = bias;
  }
  let length = values^.len;
  for @items (i in 0_u64..length) {
    let item = values^[i];
    set total = total +wrap item;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn a_split_captures_a_read_only_parameter_only_before_any_join() {
    let program = assert_rewritten(REFERENCE_SPLITS, &["summed", "biased"]);
    for name in ["summed", "biased"] {
        assert_split_helpers(&program, name);
    }
    let readonly = |name: &str| {
        program
            .functions()
            .iter()
            .find(|function| function.name() == name)
            .unwrap_or_else(|| panic!("{name} is rewritten"))
            .readonly_reference_parameters
            .len()
    };
    assert_eq!(
        readonly("_par_chunk_summed.1"),
        1,
        "summed's chunk reads its range read-only"
    );
    assert_eq!(
        readonly("_par_chunk_biased.1"),
        0,
        "biased's chunk takes a join parameter"
    );
}

/// A reduction whose frame does not fit even with only the captures its
/// chunk uses: the split is declined and the chunk's blocks go back into
/// the function.
#[test]
fn a_refused_range_split_is_rewritten() {
    let source = wide_reduction();
    let program = assert_rewritten(&source, &["folded"]);
    let ledger = &program.actualization;
    assert!(
        ledger
            .iter()
            .any(|line| line.contains("folded") && line.contains("declined:")),
        "the split is declined: {ledger:?}"
    );
    assert!(
        program
            .functions()
            .iter()
            .all(|function| function.synthesis.is_none()),
        "no chunk or splitter is synthesized"
    );
}

/// Split loops whose leaves keep indexed families private [PAR-2]: a
/// `+wrap` into one cell of a boxed run, marks of bytes, words and Bools,
/// and two field families of records, an addition and an `or`. Each family
/// passes the chunk its run's range and a flag that the range is not a
/// private one, and the splitter the run's length, once for each run.
#[test]
fn indexed_families_are_rewritten() {
    assert_rewritten(
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-add-wrap.wf"),
        &["reduce"],
    );
    assert_rewritten(
        include_bytes!("../../../../tests/programs/parallel/indexed_marks_fields.wf"),
        &["marks_one", "marks_zero", "marks_bool", "field_values"],
    );
}

/// Indexed families whose runs a reference reaches [PAR-2, OWN-7]: a run
/// behind a reference parameter, two aliases of one local reference that
/// update one family, and a `Box`'s run behind a reference parameter whose
/// length the loop reads. Each cell is matched to its family by the storage
/// its run resolves to.
const REFERENCED_FAMILIES: &[u8] =
    br#"fn mark(flags: &Box<Array<u8>>, size: u64, bits: u8) -> result: unit writes(flags) {
  for (step in 0_u64..size) {
    let index = step % 8_u64;
    if index < flags^.inner.len {
      let old = flags^.inner[index];
      let combined = ior(old, bits);
      set flags^.inner[index] = combined;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn indexed_families_behind_references_are_rewritten() {
    assert_rewritten(
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-shapes.wf"),
        &["referenced", "slots", "several_roots"],
    );
    assert_rewritten(
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-aliased-updates.wf"),
        &["direct"],
    );
    let program = assert_rewritten(REFERENCED_FAMILIES, &["mark"]);
    assert!(
        program
            .functions()
            .iter()
            .any(|function| function.blocks.iter().any(|block| {
                block.instructions.iter().any(|instruction| {
                    matches!(
                        instruction,
                        crate::IrInstruction::Define {
                            operation: crate::IrOperation::LoopSplit { indexed, .. },
                            ..
                        } if !indexed.is_empty()
                    )
                })
            })),
        "the fixture's loop splits with an indexed family"
    );
}

/// Indexed families that calls update [PAR-2]: each leaf is given a copy of
/// the block that owns their runs, which the chunk takes at its entry and
/// addresses every place the block holds in, and a call is passed the copy
/// around its argument, or the place in the copy.
#[test]
fn indexed_families_updated_through_calls_are_rewritten() {
    assert_rewritten(
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-helper-call.wf"),
        &["reduce", "composed", "nested_owner", "two_roots"],
    );
    assert_rewritten(
        crate::backend::tests::indexed_reductions::aliased_updates_of_one_operation().as_bytes(),
        &["calls", "fields", "fields_reversed", "mixed"],
    );
    assert_rewritten(
        include_bytes!("../../../../tests/programs/parallel/indexed_calls.wf"),
        &[
            "call_histogram",
            "slots_histogram",
            "call_marks",
            "shared_call_fields",
            "measure_guarded_calls",
            "empty_call_fields",
            "nested_alias_blocks",
        ],
    );
}

/// Split loops inside split loops whose leaves keep indexed families
/// private [PAR-2]: the inner split is given the ranges, the flags and the
/// block copies the outer leaf has for the families it reaches, and reduces
/// only its own.
#[test]
fn splits_inside_splits_with_indexed_families_are_rewritten() {
    assert_rewritten(
        include_bytes!("../../../../tests/programs/parallel/indexed_marks_fields.wf"),
        &["nested_families"],
    );
    assert_rewritten(
        include_bytes!("../../../../tests/programs/parallel/indexed_calls.wf"),
        &["nested_helper_fields", "nested_alias_dense"],
    );
}

/// A reduction whose loop sums an inner reduction's loop: both loops are
/// split, the inner one in the outer one's chunk [PAR-2].
const NESTED_SPLITS: &[u8] = br#"fn nested(count: u64) -> result: u64 pure {
  let total = 0_u64;
  for (i in 0_u64..count) {
    let inner = 0_u64;
    for (j in 0_u64..count) {
      set inner = inner +wrap j;
    }
    set total = total +wrap inner;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Two nested loops that write a local array, kept in a slot of the frame:
/// the inner loop's chunk captures the slot's address, which the outer
/// one's takes as a parameter [PAR-2].
const NESTED_LOCAL_WRITES: &[u8] = br#"fn filled() -> result: u64 pure {
  let row = array_filled::<u64, 8>(value: 5_u64);
  let cells = array_filled::<Array<u64, 8>, 8>(value: row);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..8_u64) {
      set cells[r][i] = i;
    }
  }
  return cells[7_u64][7_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The outer reduction of [`wide_reduction`] with an inner reduction in its
/// body: the inner loop's chunk fits once its unused captures are pruned,
/// and the outer one's does not, so the outer loop's chunk, the inner split
/// in it, goes back into the function.
fn nested_in_a_wide_reduction() -> Vec<u8> {
    let source = String::from_utf8(wide_reduction()).expect("the fixture is text");
    source
        .replace(
            "    set total = total +wrap bias31;\n",
            "    let inner = 0_u64;\n    for (j in 0_u64..2_u64) {\n      set inner = inner +wrap j;\n    }\n    let both = bias31 +wrap inner;\n    set total = total +wrap both;\n",
        )
        .into_bytes()
}

#[test]
fn splits_inside_splits_are_rewritten() {
    let chunks = |program: &crate::IrProgram| {
        program
            .functions()
            .iter()
            .filter(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
            .count()
    };
    let nested = assert_rewritten(NESTED_SPLITS, &["nested"]);
    assert_eq!(chunks(&nested), 2, "both loops are split");
    let local = assert_rewritten(NESTED_LOCAL_WRITES, &["filled"]);
    assert_eq!(
        chunks(&local),
        2,
        "both loops over the local array are split"
    );
    let wide = assert_rewritten(&nested_in_a_wide_reduction(), &["folded"]);
    assert_eq!(chunks(&wide), 1, "only the inner loop is split");
    let ledger = wide.actualization;
    let line = |wanted: &str| {
        ledger
            .iter()
            .position(|line| line.contains(wanted))
            .unwrap_or_else(|| panic!("a line says {wanted:?}: {ledger:?}"))
    };
    assert!(
        line("  declined: ") < line("  split "),
        "the outer loop's refusal is noted before the inner loop's split: {ledger:?}"
    );
}

/// Nested loops over the owner of a local `Box`, one function for each way the
/// two loops can capture it. Only `swapped_inside` changes an owner in the
/// inner loop, and `counted` reaches the run through an indexed family.
const NESTED_OWNERS: &str = r#"fn read() -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let cells = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      for (i in 0_u64..8_u64) {
        set cells[i] = one.inner;
      }
    }
  }
  return cells[7_u64];
}

fn run_read() -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let cells = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      for (i in 0_u64..8_u64) {
        set cells[i] = one.inner[i];
      }
    }
  }
  return cells[7_u64];
}

fn swapped() -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let cells = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      swap(first: &one, second: &two);
      for (i in 0_u64..8_u64) {
        set cells[i] = one.inner;
      }
    }
  }
  return cells[7_u64];
}

fn run_swapped() -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let two = box_array_filled::<u64>(count: 8_u64, value: 9_u64);
  let cells = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      swap(first: &one, second: &two);
      for (i in 0_u64..8_u64) {
        if i < one.inner.len {
          set cells[i] = one.inner[i];
        }
      }
    }
  }
  return cells[7_u64];
}

fn swapped_inside() -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..8_u64) {
      if i == 3_u64 {
        if r == 2_u64 {
          swap(first: &one, second: &two);
        }
      }
    }
  }
  return one.inner;
}

fn counted() -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let two = box_array_filled::<u64>(count: 8_u64, value: 9_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      swap(first: &one, second: &two);
      if 8_u64 <= one.inner.len {
        for (i in 0_u64..4096_u64) {
          let bucket = i % 8_u64;
          set one.inner[bucket] = one.inner[bucket] +wrap 1_u64;
        }
      }
    }
  }
  if 3_u64 < one.inner.len {
    return one.inner[3_u64];
  }
  return 1_u64;
}
"#;

/// [PAR-1] An inner split takes a `Box` owner by value where no loop around it
/// may replace it, and otherwise by the address of the slot that holds it: the
/// pointer is then loaded where the source uses it, which is all the
/// permission has compared with the replacement. An inner loop that replaces
/// the owner makes the outer one do so too, so the pairs below are all there
/// are.
#[test]
fn an_inner_split_takes_a_box_owner_from_where_the_outer_one_has_it() {
    let functions = NESTED_OWNERS.split_inclusive("\n}\n").collect::<Vec<_>>();
    let expected: [(&str, [&[&str]; 2]); 5] = [
        ("read", [&["owner"], &["owner"]]),
        ("run_read", [&["elements"], &["elements"]]),
        // The small frame also keeps the captures the loop does not use: `two`.
        ("swapped", [&["slot", "slot"], &["slot", "slot"]]),
        ("run_swapped", [&["slot", "slot"], &["slot", "slot"]]),
        ("swapped_inside", [&["slot", "slot"], &["slot", "slot"]]),
    ];
    let captured = |name: &str| {
        let function = functions
            .iter()
            .find(|function| function.contains(&format!("fn {name}(")))
            .expect("the function is there");
        let source = format!(
            "{}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n",
            function.trim(),
        );
        let program = assert_rewritten(source.as_bytes(), &[name]);
        // After the seed and the endpoints, how each chunk takes the owners.
        let mut chunks = program
            .functions()
            .iter()
            .filter(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
            .map(|chunk| {
                let mut kinds = chunk.parameters[3..]
                    .iter()
                    .filter_map(|(_, ty)| match ty {
                        crate::IrType::Address(crate::IrAddressed::Nominal(_)) => Some("slot"),
                        crate::IrType::Nominal(_) => Some("owner"),
                        crate::IrType::RuntimeBoxPayload { .. } => Some("elements"),
                        crate::IrType::Range { .. } => Some("range"),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                kinds.sort_unstable();
                kinds
            })
            .collect::<Vec<_>>();
        chunks.sort_unstable();
        chunks
    };
    for (name, kinds) in expected {
        assert_eq!(
            captured(name),
            kinds,
            "{name}: how the two chunks take the owners"
        );
    }
    let counted = captured("counted");
    assert_eq!(counted.len(), 2, "both loops are split: {counted:?}");
    assert!(
        counted.iter().any(|kinds| kinds.contains(&"range")),
        "the inner split takes the run's range: {counted:?}"
    );
}

/// The loop over two range references reads one and writes the other.
#[test]
fn range_references_are_rewritten() {
    let program = assert_rewritten(CHUNKS, &["write_work"]);
    assert_split_helpers(&program, "write_work");
}

/// Check the source once and run every rewrite mode on that checked program.
/// Keep the version offering every permitted call for assertions about
/// split helpers and overlap groups. Debug builds validate each step.
fn assert_rewritten(source: &[u8], names: &[&str]) -> crate::IrProgram {
    with_checked(source, |checked| {
        let target = TargetLayout::host().expect("the host has a layout");
        let mut all_offers = None;
        for overlap in OVERLAP_MODES {
            let program =
                rewrite_checked(&checked, overlap, target, None).unwrap_or_else(|failure| {
                    panic!("{overlap:?}: the program is rewritten: {failure:?}")
                });
            assert_eq!(
                program.recursion_budget().is_some(),
                overlap != OverlapLowering::Off,
                "{overlap:?}: only an overlap lowering carries a recursion budget"
            );
            for name in names {
                assert!(
                    program
                        .functions()
                        .iter()
                        .any(|function| function.name() == *name),
                    "{overlap:?}: {name} is rewritten"
                );
            }
            if overlap == OverlapLowering::On {
                all_offers = Some(program);
            }
        }
        all_offers.expect("the overlap modes include all permitted calls")
    })
}

/// The run phase of `source` under `overlap`.
fn rewritten(source: &[u8], overlap: OverlapLowering) -> crate::IrProgram {
    with_checked(source, |checked| {
        let target = TargetLayout::host().expect("the host has a layout");
        rewrite_checked(&checked, overlap, target, None)
            .unwrap_or_else(|failure| panic!("{overlap:?}: the program is rewritten: {failure:?}"))
    })
}

/// No access in `BASICS` reaches a root in place: every read, write and
/// call argument takes a binding's value, so no root keeps a slot and no
/// address is taken.
#[test]
fn ordinary_statements_and_loops_keep_every_root_as_a_value() {
    let program = rewritten(BASICS, OverlapLowering::Off);
    for name in ["helper", "basics", "main"] {
        let function = program
            .functions()
            .iter()
            .find(|function| function.name() == name)
            .unwrap_or_else(|| panic!("{name} is rewritten"));
        let addressed = function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: crate::IrOperation::AddressOf { .. },
                        ..
                    }
                )
            })
            .collect::<Vec<_>>();
        assert!(
            addressed.is_empty(),
            "{name} takes no address: {addressed:?}"
        );
    }
}

/// Structs and enum variants built from field values, fields read from
/// struct values, and discarded results released whole and by their parts.
/// A call is not an atom [GRAM-5], so each call result a field is read from
/// or a field is built from is bound first.
const VALUES: &[u8] = br#"struct Pair {
  first: u64;
  second: u64;
}

struct Holder {
  count: u64;
  cell: Box<u64>;
}

enum Choice {
  Some(value: u64);
  Nothing();
}

fn pair(value: u64) -> result: Pair pure {
  return Pair(first: value, second: 1_u64);
}

fn some(value: u64) -> result: Choice pure {
  if value == 0_u64 {
    return Choice::Nothing();
  }
  return Choice::Some(value: value);
}

fn fields(value: u64) -> result: u64 pure {
  let made = pair(value: value);
  let other = pair(value: 2_u64);
  return made.first +wrap other.second;
}

fn boxed(value: u64) -> result: Box<u64> pure {
  return box_new::<u64>(value: value);
}

fn holder(value: u64) -> result: Holder pure {
  let cell = box_new::<u64>(value: value);
  return Holder(count: value, cell: move cell);
}

fn discards(value: u64) -> result: u64 pure {
  boxed(value: value);
  holder(value: value);
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Writes to field paths of a struct held as a value, nested and not, and of
/// one kept in a slot because it is borrowed, a move of one field of a
/// struct whose other field the move leaves to be released, an element
/// written and read at constant subscripts, each offset evaluated after the
/// base it indexes [SET-1], and a `Box`'s content read from a root kept in a
/// slot, through a reference, and from a root held as a value.
const PLACES: &[u8] = br#"struct Pair {
  first: u64;
  second: u64;
}

struct Outer {
  inner: Pair;
  count: u64;
}

struct Two {
  left: Box<u64>;
  right: Box<u64>;
}

fn pair(value: u64) -> result: Pair pure {
  return Pair(first: value, second: 1_u64);
}

fn written(value: u64) -> result: u64 pure {
  let made = pair(value: value);
  set made.first = 3_u64;
  let outer = Outer(inner: made, count: value);
  set outer.inner.second = value;
  return outer.inner.second +wrap made.first;
}

fn peek(pair: &Pair) -> result: u64 reads(pair) {
  return pair^.first;
}

fn stored(value: u64) -> result: u64 pure {
  let made = pair(value: value);
  let seen = peek(pair: &made);
  set made.second = seen;
  return made.second;
}

fn two(value: u64) -> result: Two pure {
  let left = box_new::<u64>(value: value);
  let right = box_new::<u64>(value: value);
  return Two(left: move left, right: move right);
}

fn taken(value: u64) -> result: Box<u64> pure {
  let both = two(value: value);
  return move both.left;
}

fn partly(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let left = both.left.inner;
  return left;
}

fn partly_kept(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let seen = peek_box(cell: &both.right);
  return seen;
}

fn replaced(value: u64) -> result: u64 pure {
  let cell = box_new::<u64>(value: value);
  let other = box_new::<u64>(value: 2_u64);
  set cell = move other;
  return cell.inner;
}

fn replaced_kept(value: u64) -> result: u64 pure {
  let cell = box_new::<u64>(value: value);
  let seen = peek_box(cell: &cell);
  let other = box_new::<u64>(value: seen);
  set cell = move other;
  return cell.inner;
}

fn replaced_field(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let other = box_new::<u64>(value: 3_u64);
  set both.left = move other;
  let left = move both.left;
  return left.inner;
}

fn replaced_whole(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let other = two(value: 1_u64);
  set both = move other;
  let left = move both.left;
  return left.inner;
}

fn replaced_through(cell: &Box<u64>, value: u64) -> result: unit writes(cell) {
  let other = box_new::<u64>(value: value);
  set cell^ = move other;
  return unit;
}

struct Record {
  values: Array<u8, 2>;
}

fn element(record: Record) -> result: u8 pure {
  let local = record;
  set local.values[0_u64] = 3_u8;
  return local.values[1_u64];
}

fn peek_box(cell: &Box<u64>) -> result: u64 reads(cell) {
  return cell^.inner;
}

fn boxed_reads(value: u64) -> result: u64 pure {
  let cell = box_new::<u64>(value: value);
  let seen = peek_box(cell: &cell);
  let inner = cell.inner;
  return inner +wrap seen;
}

fn held_reads(value: u64) -> result: u64 pure {
  let made = pair(value: value);
  let cell = box_new::<Pair>(value: made);
  return cell.inner.first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn writes_and_moves_below_a_root_are_rewritten() {
    // How many writes and moves below a root, and releases below one, a
    // function's analysis phase holds.
    let below = |name: &str| {
        let function = analysis_of(PLACES, name);
        let steps =
            |place: crate::IrPlaceId| !function.analysis.places[place.index()].steps.is_empty();
        let mut counts = (0, 0);
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Write { place, .. }) => {
                    counts.0 += usize::from(steps(*place));
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Take {
                    place,
                    residual_drops,
                    ..
                }) => counts.0 += usize::from(steps(*place) && !residual_drops.is_empty()),
                IrInstruction::Analysis(IrAnalysisInstruction::Release { place }) => {
                    counts.1 += usize::from(steps(*place));
                }
                _ => {}
            }
        }
        counts
    };
    assert_eq!(below("written"), (2, 0), "written writes two field paths");
    assert_eq!(
        below("stored"),
        (1, 0),
        "stored writes a field of a borrowed root"
    );
    assert_eq!(
        below("taken"),
        (1, 0),
        "taken moves a field and leaves one to release"
    );
    // [STOR-3] each releases its struct's two `Box` fields one by one at the
    // scope's end, from a root held as a value and from one kept in a slot.
    assert_eq!(
        below("partly"),
        (0, 2),
        "partly releases two fields of a root"
    );
    assert_eq!(
        below("partly_kept"),
        (0, 2),
        "partly_kept releases two fields of a slot"
    );
    // [WIN-3] each `replaced` function commits once over a live `Box`, or a
    // struct of two, which the commit releases: held as a value, kept in a
    // slot, a field, the whole struct, and through a reference.
    for name in [
        "replaced",
        "replaced_kept",
        "replaced_field",
        "replaced_whole",
        "replaced_through",
    ] {
        let function = analysis_of(PLACES, name);
        let displacing = function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::Write {
                        displaces_live_value: true,
                        ..
                    })
                )
            })
            .count();
        assert_eq!(displacing, 1, "{name} displaces one live value");
    }
    assert_rewritten(
        PLACES,
        &[
            "written",
            "peek",
            "stored",
            "two",
            "taken",
            "partly",
            "partly_kept",
            "replaced",
            "replaced_kept",
            "replaced_field",
            "replaced_whole",
            "replaced_through",
            "element",
            "peek_box",
            "boxed_reads",
            "held_reads",
        ],
    );
}

/// The roots kept in a slot are read from the attached phase's marks: the
/// root a function writes at an element, or borrows, keeps a slot, one
/// written only at its fields does not, and with the marks cleared no root
/// keeps one.
#[test]
fn a_root_keeps_a_slot_only_where_an_access_reaches_it_in_place() {
    with_checked(PLACES, |checked| {
        let analysis = ProgramAnalysis::of(&checked.data);
        let slots = |name: &str, clear: bool| {
            let function = checked
                .data
                .functions
                .iter()
                .find(|function| function.name == name)
                .unwrap_or_else(|| panic!("{name} is checked"));
            let mut built = analysis.build(function).expect("builds");
            attach(&mut built).expect("attaches");
            let mut marked = 0;
            for instruction in built
                .blocks
                .iter_mut()
                .flat_map(|block| &mut block.instructions)
            {
                if let IrInstruction::Analysis(
                    IrAnalysisInstruction::Read { in_place, .. }
                    | IrAnalysisInstruction::Take { in_place, .. }
                    | IrAnalysisInstruction::Write { in_place, .. }
                    | IrAnalysisInstruction::Borrow { in_place, .. },
                ) = instruction
                    && *in_place
                {
                    marked += 1;
                    *in_place = !clear;
                }
            }
            let first = match function.body.as_deref().and_then(<[_]>::first) {
                Some(crate::semantic::CheckedStatement::Let { binding, .. }) => *binding,
                other => panic!("{name} starts with a let: {other:?}"),
            };
            let slots = Storages::of(&built, function).slots().clone();
            (
                marked,
                slots
                    .into_iter()
                    .map(|binding| binding == first)
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(
            slots("written", false).1,
            vec![],
            "written writes only fields"
        );
        for name in ["stored", "element", "boxed_reads"] {
            let (marked, kept) = slots(name, false);
            assert!(marked > 0, "{name} reaches a root in place");
            assert_eq!(kept, vec![true], "{name} keeps its first binding in a slot");
            assert_eq!(
                slots(name, true),
                (marked, vec![]),
                "{name} keeps no slot unmarked"
            );
        }
    });
}

/// Measures read at run time and fixed by the measure table, of a window
/// kept in a slot and of an inline array held as a value; the whole referent
/// of a reference parameter; a scalar and an array constant, read whole,
/// by element and by measure; and a value initializer whose arms give
/// ranges of a constant.
const STORAGE: &[u8] = br#"struct Pair {
  first: u64;
  second: u64;
}

const limit: u64 = 7_u64;

const table: Array<u8, 4> =[10_u8, 20_u8, 30_u8, 40_u8];

fn measured(value: u64) -> result: u64 pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: value);
  let length = window.len;
  let capacity = window.cap;
  let values = array_filled::<u64, 3>(value: value);
  let count = values.len;
  let first = length +wrap capacity;
  return first +wrap count;
}

fn whole(pair: &Pair) -> result: Pair reads(pair) {
  return pair^;
}

fn constants() -> result: u64 pure {
  let picked = table[2_u64];
  let count = table.len;
  let wide = cvt::<u8, u64>(picked);
  let sum = wide +wrap count;
  return sum +wrap limit;
}

fn given_range(flag: Bool) -> result: u64 pure {
  let source = if flag {
    give &table[0_u64..2_u64];
  } else {
    give &table[1_u64..4_u64];
  }
  return source^.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn measures_references_and_constants_are_rewritten() {
    assert_rewritten(STORAGE, &["measured", "whole", "constants", "given_range"]);
}

/// Borrows below a root: a field of a struct kept in a slot and one below a
/// reference, an element of a range, ranges formed over an inline array,
/// over a boxed array and over a range, and a subscript whose offset reads
/// a place.
const BORROWS: &[u8] = br#"struct Pair {
  first: u64;
  second: u64;
}

fn pair(value: u64) -> result: Pair pure {
  return Pair(first: value, second: 1_u64);
}

fn read_one(value: &u64) -> result: u64 reads(value) {
  return value^;
}

fn sum(values: &[u64]) -> result: u64 reads(values) {
  let length = values^.len;
  let total = 0_u64;
  for @items (i in 0_u64..length) {
    let item = values^[i];
    set total = total +wrap item;
  }
  return total;
}

fn fields(value: u64) -> result: u64 pure {
  let made = pair(value: value);
  let first = read_one(value: &made.first);
  return first;
}

fn through(pair: &Pair) -> result: u64 reads(pair) {
  return read_one(value: &pair^.second);
}

fn elements(values: &[u64]) -> result: u64 reads(values) {
  let length = values^.len;
  if length < 2_u64 {
    return 0_u64;
  }
  let second = read_one(value: &values^[1_u64]);
  let rest = &values^[1_u64..length];
  let tail = sum(values: rest);
  return second +wrap tail;
}

fn ranges(value: u64) -> result: u64 pure {
  let values = array_filled::<u64, 4>(value: value);
  let front = &values[0_u64..2_u64];
  let first = sum(values: front);
  let cell = box_array_filled::<u64>(count: 3_u64, value: value);
  let length = cell.inner.len;
  let all = &cell.inner[0_u64..length];
  let second = sum(values: all);
  return first +wrap second;
}

fn indexed(value: u64) -> result: u64 pure {
  let values = array_filled::<u64, 4>(value: value);
  let made = pair(value: 1_u64);
  if made.second < values.len {
    return read_one(value: &values[made.second]);
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn borrows_below_a_root_are_rewritten() {
    assert_rewritten(
        BORROWS,
        &["fields", "through", "elements", "ranges", "indexed"],
    );
}

/// A match on an enum whose arms all return, and one that continues, whose
/// first arm binds a payload while its `..` covers a `Box` the match
/// consumes [GRAM-8]; and a match on a field reached through a reference,
/// whose arm borrows its payload.
const MATCHES: &[u8] = br#"enum Choice {
  Some(value: u64);
  Nothing();
}

enum Slot {
  Full(count: u64, cell: Box<u64>);
  Empty();
}

fn some(value: u64) -> result: Choice pure {
  if value == 0_u64 {
    return Choice::Nothing();
  }
  return Choice::Some(value: value);
}

fn chosen(value: u64) -> result: u64 pure {
  let picked = some(value: value);
  match picked {
    Some(value: inner) => {
      return inner;
    }
    Nothing() => {
      return 0_u64;
    }
  }
}

fn twice(value: u64) -> result: u64 pure {
  return value +wrap value;
}

fn ordered(value: u64) -> result: u64 pure {
  let picked = some(value: value);
  match picked {
    Some(value: inner) => {
      if inner == 1_u64 {
      } else {
        return twice(value: inner);
      }
    }
    Nothing() => {
      return twice(value: value);
    }
  }
  return value;
}

fn counted(value: u64) -> result: u64 pure {
  let cell = box_new::<u64>(value: value);
  let slot = Slot::Full(count: value, cell: move cell);
  let total = 1_u64;
  match move slot {
    Full(count: seen, ..) => {
      set total = seen;
    }
    Empty(..) => {
    }
  }
  return total;
}

struct Envelope {
  slot: Slot;
}

fn inspect(envelope: &Envelope) -> result: u64 reads(envelope.slot) {
  match envelope^.slot {
    Full(cell: kept, ..) => {
      return kept^.inner;
    }
    Empty() => {
      return 0_u64;
    }
  }
}

fn first(cell: &Option<u64>) -> result: u64 reads(cell) {
  match &cell^ {
    None() => {
      return 0_u64;
    }
    Some(value: inner) => {
      return inner^;
    }
  }
}

fn selected(cell: &Option<u64>) -> result: unit writes(cell) {
  match &cell^ {
    None() => {
      return unit;
    }
    Some(..) => {
      set cell^.Some.value = 41_u64;
      return unit;
    }
  }
}

struct Sample {
  byte: u8;
  marker: u64;
}

enum Packet {
  Empty();
  Full(sample: Sample);
}

fn element_byte(observed: &[Option<u8>]) -> result: u8 reads(observed) {
  if 0_u64 < observed^.len {
    match observed^[0_u64] {
      None() => {
        return 2_u8;
      }
      Some(value: found) => {
        return found^;
      }
    }
  }
  return 1_u8;
}

fn packet_byte(observed: &[Packet]) -> result: u8 reads(observed) {
  if 0_u64 < observed^.len {
    match observed^[0_u64] {
      Full(sample: seen) => {
        if seen^.marker == 99_u64 {
          return seen^.byte;
        }
        return 3_u8;
      }
      Empty() => {
        return 4_u8;
      }
    }
  }
  return 5_u8;
}

enum Tree {
  Leaf(weight: u64);
  Node(left: Box<Tree>, weight: u64);
}

fn heaviest(tree: &Box<Tree>) -> result: u64 writes(tree) {
  match tree^.inner {
    Leaf(weight: own) => {
      set own^ = own^ +wrap 1_u64;
      return own^;
    }
    Node(left: below, weight: own) => {
      let deeper = heaviest(tree: below);
      return deeper +wrap own^;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn enum_matches_are_rewritten() {
    let covered = analysis_of(MATCHES, "counted")
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Discard { drops, .. })
                if !drops.is_empty())
        });
    assert!(
        covered,
        "counted's arm releases the payload its `..` covers"
    );
    let inspect = analysis_of(MATCHES, "inspect");
    let payload = inspect
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) => matches!(
                inspect.analysis.places[place.index()].steps.as_slice(),
                [_, _, crate::IrStep::Payload { .. }]
            ),
            _ => false,
        });
    assert!(
        payload,
        "inspect's arm borrows a payload below a field of its referent"
    );
    assert_rewritten(
        MATCHES,
        &[
            "chosen",
            "ordered",
            "counted",
            "inspect",
            "first",
            "selected",
            "element_byte",
            "packet_byte",
            "heaviest",
        ],
    );
}

/// Self transfers in tail position: one of scalars, and one whose first
/// parameter is borrowed, so its body keeps it in a slot.
const TAILS: &[u8] = br#"fn read_one(value: &u64) -> result: u64 reads(value) {
  return value^;
}

fn summed(value: u64, total: u64) -> result: u64 pure {
  if value == 0_u64 {
    return total;
  }
  let next = value -wrap 1_u64;
  let sum = total +wrap value;
  return summed(value: next, total: sum);
}

fn counted(value: u64, total: u64) -> result: u64 pure {
  if value == 0_u64 {
    return total;
  }
  let seen = read_one(value: &value);
  let next = value -wrap 1_u64;
  let sum = total +wrap seen;
  return counted(value: next, total: sum);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn self_transfers_are_rewritten() {
    for name in ["summed", "counted"] {
        let transfers = analysis_of(TAILS, name)
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|instruction| {
                matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                    if call.tail_transfer)
            });
        assert!(transfers, "{name} transfers to itself in tail position");
    }
    assert_rewritten(TAILS, &["summed", "counted"]);
}

/// Destructuring `let`s of a struct, one whose `..` covers a `Box` and one
/// whose binders are borrowed, so each is kept in a slot [GRAM-4], and
/// propagations [OP-14], one whose `Err` path releases a `Box` live at the
/// `propagate`.
const DESTRUCTURES: &[u8] = br#"struct Two {
  left: Box<u64>;
  right: Box<u64>;
}

fn two(value: u64) -> result: Two pure {
  let left = box_new::<u64>(value: value);
  let right = box_new::<u64>(value: value);
  return Two(left: move left, right: move right);
}

fn halves(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let Two(left: kept, ..) = move both;
  return kept.inner;
}

fn peek_box(cell: &Box<u64>) -> result: u64 reads(cell) {
  return cell^.inner;
}

fn halves_kept(value: u64) -> result: u64 pure {
  let both = two(value: value);
  let Two(left: one, right: other) = move both;
  let seen = peek_box(cell: &one);
  let more = peek_box(cell: &other);
  return seen +wrap more;
}

fn doubled(x: u8) -> result: Result<u8, Overflow> pure {
  let sum = x +checked x;
  let value = propagate sum;
  return Ok<u8, Overflow>(value: value);
}

fn guarded(x: u8) -> result: Result<u8, Overflow> pure {
  let cell = box_new::<u8>(value: x);
  let sum = x +checked x;
  let value = propagate sum;
  let inner = cell.inner;
  let total = value +wrap inner;
  return Ok<u8, Overflow>(value: total);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn destructurings_and_propagations_are_rewritten() {
    // Each function reaches the form it is here for: a struct destructuring
    // with a covered field, and propagations, one releasing on its `Err`
    // path.
    let covers = analysis_of(DESTRUCTURES, "halves")
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Destructure {
                variant: None,
                covered,
                ..
            }) if !covered.is_empty())
        });
    assert!(covers, "halves destructures a struct and covers a field");
    let errors = |name: &str| {
        let function = analysis_of(DESTRUCTURES, name);
        function
            .blocks
            .iter()
            .filter(|block| {
                block.instructions.iter().any(|instruction| {
                    matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Destructure {
                            variant: Some(1),
                            ..
                        })
                    )
                })
            })
            .map(|block| {
                block
                    .instructions
                    .iter()
                    .filter(|instruction| {
                        matches!(
                            instruction,
                            IrInstruction::Analysis(IrAnalysisInstruction::Release { .. })
                        )
                    })
                    .count()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        errors("doubled"),
        [0],
        "doubled propagates once, releasing nothing"
    );
    assert_eq!(
        errors("guarded"),
        [1],
        "guarded's `Err` path releases its Box"
    );
    assert_rewritten(
        DESTRUCTURES,
        &["two", "halves", "halves_kept", "doubled", "guarded"],
    );
}

#[test]
fn constructions_projections_and_discards_are_rewritten() {
    // The fixture reaches the analysis kinds the test is meant for: a
    // struct and a variant construction, and a discard released by parts.
    let analysis = |name: &str| -> Vec<IrAnalysisInstruction> {
        analysis_of(VALUES, name)
            .blocks
            .into_iter()
            .flat_map(|block| block.instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Analysis(analysis) => Some(analysis),
                _ => None,
            })
            .collect()
    };
    let constructs = |name: &str, variant: bool| {
        analysis(name).iter().any(|instruction| {
            matches!(instruction, IrAnalysisInstruction::Construct { variant: built, .. }
                if built.is_some() == variant)
        })
    };
    assert!(constructs("pair", false), "pair builds a struct");
    assert!(constructs("some", true), "some builds a variant");
    assert!(
        analysis("discards").iter().any(|instruction| matches!(
            instruction,
            IrAnalysisInstruction::Discard { drops, .. }
                if drops.iter().any(|drop| !drop.fields.is_empty())
        )),
        "discards releases a part of a discarded value"
    );
    assert_rewritten(
        VALUES,
        &["pair", "some", "fields", "boxed", "holder", "discards"],
    );
}

/// Bound spawns awaited at their binding's first use, at the end of a loop
/// body and before a branch that names the binding, an unbound spawn, and
/// two returns that join them.
const SPAWNS: &[u8] = br#"fn tick(value: u64) -> result: u64 pure waits {
  return value;
}

fn fire(value: u64) -> result: unit pure waits {
  return unit;
}

fn spawns(limit: u64) -> result: u64 pure waits {
  let sum = 0_u64;
  for @joined (index in 0_u64..limit) {
    let pending = spawn tick(value: index);
    set sum = sum +wrap pending;
  }
  spawn fire(value: sum);
  for @ends (index in 0_u64..limit) {
    let unused = spawn tick(value: index);
    set sum = sum +wrap 1_u64;
  }
  let last = spawn tick(value: sum);
  if last == 0_u64 {
    return 1_u64;
  }
  return last;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn a_spawn_starts_a_context_awaited_and_joined_where_the_plan_says() {
    let expanded = expanded_of(SPAWNS, "spawns");
    assert_eq!(expanded.phase, IrPhase::Expanded);
    assert_eq!(validated(&expanded), Ok(()));
    let analysis = |instruction: &IrInstruction| match instruction {
        IrInstruction::Analysis(analysis) => Some(analysis.clone()),
        _ => None,
    };
    let mut starts = Vec::new();
    let mut awaits = 0;
    let mut joins = 0;
    for block in &expanded.blocks {
        let instructions = block
            .instructions
            .iter()
            .filter_map(analysis)
            .collect::<Vec<_>>();
        for (position, instruction) in instructions.iter().enumerate() {
            match instruction {
                IrAnalysisInstruction::Call { .. } => {
                    panic!("a spawned call is left: {instruction:?}")
                }
                IrAnalysisInstruction::Discard { .. } => panic!("a discarded result is left"),
                IrAnalysisInstruction::ContextStart { bound, drops, .. } => {
                    assert!(drops.is_empty(), "no result here owns a release");
                    starts.push(*bound);
                }
                IrAnalysisInstruction::ContextAwait { result, start, .. } => {
                    awaits += 1;
                    assert!(
                        expanded
                            .blocks
                            .iter()
                            .flat_map(|block| &block.instructions)
                            .any(|instruction| matches!(
                                instruction,
                                IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
                                    start: started,
                                    bound: true,
                                    ..
                                }) if started == start
                            )),
                        "an await names a bound start"
                    );
                    assert!(
                        matches!(
                            instructions.get(position + 1),
                            Some(IrAnalysisInstruction::Write { value, declares: true, .. })
                                if value == result
                        ),
                        "the binding is written by the await's result right after it"
                    );
                }
                IrAnalysisInstruction::ContextJoin { .. } => {
                    joins += 1;
                    assert_eq!(position + 1, instructions.len(), "a join ends its block");
                    assert!(matches!(
                        block.terminator,
                        crate::IrTerminator::Return { .. }
                    ));
                }
                _ => {}
            }
        }
    }
    assert_eq!(
        starts,
        vec![true, false, true, true],
        "three bound starts and one unbound"
    );
    assert_eq!(awaits, 3, "each bound start is awaited once");
    assert_eq!(joins, 2, "each return joins");
}

#[test]
fn spawns_are_rewritten() {
    assert_rewritten(SPAWNS, &["tick", "fire", "spawns", "main"]);
}

/// A bound spawn nothing reads, before a loop that never ends: the plan
/// awaits it at its block's end, which control never reaches, so the
/// context is started and never awaited.
const UNREACHED_AWAIT: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/wait3-pos-unreached-join.wf");

#[test]
fn a_spawn_whose_block_never_reaches_its_end_is_never_awaited() {
    let program = rewritten(UNREACHED_AWAIT, OverlapLowering::Off);
    let spin = program
        .functions()
        .iter()
        .find(|function| function.name() == "spin")
        .expect("spin is rewritten");
    let operations = spin
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Define { operation, .. } => Some(operation),
            _ => None,
        })
        .collect::<Vec<_>>();
    let starts = operations
        .iter()
        .filter(|operation| matches!(operation, crate::IrOperation::ContextStartBound { .. }))
        .count();
    let awaits = operations
        .iter()
        .filter(|operation| matches!(operation, crate::IrOperation::ContextAwait { .. }))
        .count();
    assert_eq!(
        (starts, awaits),
        (1, 0),
        "the bound spawn starts and is never awaited"
    );
}

/// Sibling calls a permitted run hands out together [PAR-1]: two calls
/// around a statement that is not a call; two whose second binding is kept
/// in a slot because it is borrowed later, which it may be only as the
/// group's last member, and two whose first is, which ends its group alone;
/// a run an implicit await cuts in two; and a conditional call beside
/// another, handed out as a call of its guard function, once with a call
/// that writes nothing and once with one that writes through a reference.
const OVERLAPS: &[u8] = br#"fn heavy(n: u64) -> result: u64 pure {
  return n +wrap 1_u64;
}

fn read_one(value: &u64) -> result: u64 reads(value) {
  return value^;
}

fn fetch(n: u64) -> result: u64 pure waits {
  return n;
}

fn touch(n: u64) -> result: unit pure {
  return unit;
}

fn fill(v: &[u64]) -> result: unit writes(v) {
  let n = v^.len;
  if n > 0_u64 {
    set v^[0_u64] = 7_u64;
  }
  return unit;
}

fn guarded(n: u64, go: Bool) -> result: u64 pure {
  if go {
    touch(n: n);
  }
  touch(n: n);
  return n;
}

fn both(a: &[u64], b: &[u64], go: Bool) -> result: unit writes(a), writes(b) {
  if go {
    fill(v: a);
  }
  fill(v: b);
  return unit;
}

fn pair(n: u64) -> result: u64 pure {
  let a = heavy(n: n);
  let k = n +wrap 2_u64;
  let b = heavy(n: n);
  let ab = a +wrap b;
  return ab +wrap k;
}

fn kept_last(n: u64) -> result: u64 pure {
  let a = heavy(n: n);
  let b = heavy(n: n);
  let seen = read_one(value: &b);
  return a +wrap seen;
}

fn kept_first(n: u64) -> result: u64 pure {
  let a = heavy(n: n);
  let b = heavy(n: n);
  let seen = read_one(value: &a);
  return b +wrap seen;
}

fn awaited(n: u64) -> result: u64 pure waits {
  let delayed = spawn fetch(n: n);
  let a = heavy(n: n);
  let b = heavy(n: n);
  let c = heavy(n: delayed);
  let d = heavy(n: n);
  let ab = a +wrap b;
  let cd = c +wrap d;
  return ab +wrap cd;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let outcome = spawn awaited(n: 4_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn overlap_groups_are_rewritten() {
    let program = assert_rewritten(
        OVERLAPS,
        &[
            "pair",
            "kept_last",
            "kept_first",
            "awaited",
            "guarded",
            "both",
            "main",
        ],
    );
    let groups = |name: &str| {
        program
            .functions()
            .iter()
            .find(|function| function.name() == name)
            .map(|function| {
                function
                    .overlaps
                    .iter()
                    .map(|group| group.members.len())
                    .collect::<Vec<_>>()
            })
    };
    // The fixture gives the cases the groups they are about.
    assert_eq!(groups("pair"), Some(vec![2]));
    assert_eq!(groups("kept_last"), Some(vec![2]));
    assert_eq!(groups("awaited"), Some(vec![2, 2]));
    assert_eq!(groups("guarded"), Some(vec![2]));
    assert_eq!(groups("both"), Some(vec![2]));
    let guards = program
        .functions()
        .iter()
        .filter(|function| function.name().starts_with("_par_cond_"))
        .count();
    assert_eq!(guards, 2, "each conditional call is a guard function's");
}

/// An atomic statement with a guard over one object, and one whose object
/// its block takes lazily, beside a bound spawn awaited at the loop body's
/// end.
const ATOMICS: &[u8] = include_bytes!("../../../../tests/programs/bound_context_block_end.wf");

/// The expanded phase of the function named `name` in `source`.
fn expanded_of(source: &[u8], name: &str) -> IrFunction {
    expanded_with(source, name, OverlapLowering::Off).0
}

/// The expanded phase of the function named `name` in `source` under
/// `overlap`, with the layout the step writes.
fn expanded_with(source: &[u8], name: &str, overlap: OverlapLowering) -> (IrFunction, Layout) {
    let (function, layout, _) = expanded_counting(source, name, overlap);
    (function, layout)
}

/// [`expanded_with`], and the work of the step on sets of places.
fn expanded_counting(
    source: &[u8],
    name: &str,
    overlap: OverlapLowering,
) -> (IrFunction, Layout, counted::Work) {
    with_checked(source, |checked| {
        let target = TargetLayout::host().expect("the host has a layout");
        let mut expanded = None;
        let _unfinished = crate::lowering::builder::lower_program_with(
            &checked,
            overlap,
            target,
            None,
            |setup| {
                let index = setup
                    .symbols
                    .iter()
                    .position(|symbol| symbol == name)
                    .unwrap_or_else(|| panic!("{name} is lowered"));
                let checked_function = setup.function(index)?;
                let mut function = ProgramAnalysis::of(setup.data)
                    .build(checked_function)
                    .unwrap_or_else(|failure| {
                        panic!("{name}'s analysis phase builds: {failure:?}")
                    });
                attach(&mut function).expect("attaches");
                let storages = Storages::of(&function, checked_function);
                let context = setup.context(index)?;
                counted::take();
                let layout = expand(
                    &mut function,
                    checked_function,
                    &storages,
                    &context,
                    overlap,
                    setup.permissions(checked_function),
                )
                .expect("expands");
                expanded = Some((function, layout, counted::take()));
                // The test reads this one function, so the program stops
                // here, unfinished.
                Err(crate::lowering::LoweringFailure::InvalidCheckedProgram)
            },
        );
        expanded.expect("the function was expanded")
    })
}

/// Each block's atomic steps, in order.
fn atomic_steps(function: &IrFunction) -> Vec<Vec<crate::IrAtomicStep>> {
    function
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .filter_map(|instruction| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Atomic(step)) => {
                        Some(step.clone())
                    }
                    _ => None,
                })
                .collect()
        })
        .collect()
}

#[test]
fn a_guarded_atomic_statement_retries_its_acquisition_and_watches_its_object() {
    use crate::IrAtomicStep;
    let expanded = expanded_of(ATOMICS, "wait_until_set");
    assert_eq!(expanded.phase, IrPhase::Expanded);
    assert_eq!(validated(&expanded), Ok(()));
    assert!(
        !expanded
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|instruction| matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. })
            )),
        "the guard's wait becomes the retried acquisition"
    );
    let steps = atomic_steps(&expanded);
    let block_of = |wanted: &dyn Fn(&IrAtomicStep) -> bool| {
        steps
            .iter()
            .position(|steps| steps.iter().any(wanted))
            .unwrap_or_else(|| panic!("a step is placed: {steps:?}"))
    };
    let acquire = block_of(&|step| matches!(step, IrAtomicStep::Take { first: true, .. }));
    assert!(
        matches!(steps[acquire].first(), Some(IrAtomicStep::Begin)),
        "the acquisition begins the statement again before it takes: {:?}",
        steps[acquire]
    );
    let watch = block_of(&|step| matches!(step, IrAtomicStep::Watch { .. }));
    let Some(IrAtomicStep::Watch {
        test: Some(test), ..
    }) = steps[watch].first()
    else {
        panic!("the watch carries a wake test: {:?}", steps[watch]);
    };
    assert_eq!(test.atoms.len(), 1, "`value^ != 0` is one atom");
    assert!(
        matches!(expanded.blocks[watch].terminator, crate::IrTerminator::Jump { target, .. } if target.index() == acquire),
        "a false guard parks and takes again"
    );
    let crate::IrTerminator::Match { targets, .. } = &expanded.blocks[acquire].terminator else {
        panic!("the guard decides");
    };
    assert_eq!(targets.len(), 2);
    assert_eq!(targets[1].block.index(), watch, "a false guard watches");
    let proceed = targets[0].block.index();
    assert!(
        matches!(
            steps[proceed].as_slice(),
            [
                IrAtomicStep::Release { watched: false, .. },
                IrAtomicStep::End
            ]
        ),
        "the block runs, then releases its object and ends the statement: {:?}",
        steps[proceed]
    );
    assert!(
        !steps
            .iter()
            .flatten()
            .any(|step| matches!(step, IrAtomicStep::Flag { .. }))
    );
}

#[test]
fn an_atomic_block_takes_its_object_at_first_use_behind_a_taken_word() {
    use crate::IrAtomicStep;
    let expanded = expanded_of(ATOMICS, "main");
    assert_eq!(validated(&expanded), Ok(()));
    let steps = atomic_steps(&expanded);
    let flags = steps
        .iter()
        .flatten()
        .filter(|step| matches!(step, IrAtomicStep::Flag { .. }))
        .count();
    assert_eq!(flags, 1, "the lazily taken group has one taken word");
    let take = steps
        .iter()
        .position(|steps| {
            matches!(
                steps.as_slice(),
                [
                    IrAtomicStep::Take { first: true, .. },
                    IrAtomicStep::Mark { taken: true, .. }
                ]
            )
        })
        .unwrap_or_else(|| panic!("a block takes and marks: {steps:?}"));
    let release = steps
        .iter()
        .position(|steps| {
            matches!(
                steps.as_slice(),
                [
                    IrAtomicStep::Release { watched: false, .. },
                    IrAtomicStep::Mark { taken: false, .. }
                ]
            )
        })
        .unwrap_or_else(|| panic!("a block releases and clears: {steps:?}"));
    for (work, tag) in [(take, 1), (release, 0)] {
        let tests = expanded
            .blocks
            .iter()
            .filter(|block| {
                matches!(&block.terminator, crate::IrTerminator::Match { targets, .. }
                    if targets.iter().any(|target| target.block.index() == work && target.tag == tag))
            })
            .count();
        assert_eq!(tests, 1, "one taken-word test leads to block {work}");
    }
    assert!(
        steps
            .iter()
            .any(|steps| matches!(steps.as_slice(), [IrAtomicStep::End])),
        "the statement ends where both paths meet"
    );
}

#[test]
fn atomic_statements_are_rewritten() {
    assert_rewritten(ATOMICS, &["wait_until_set", "main"]);
}

/// Atomic statements over two objects of one type, which form one lock
/// group taken through a record [SHARE-2], one with a guard; and a guard
/// over two objects of different types, one compared by a field of its
/// state, whose false guard watches both through a watch record.
const GROUPS: &[u8] = br#"alias CancelState = std::time::CancelState;

fn agreed(first: &SharedRead<CancelState>, second: &SharedRead<CancelState>) -> result: Bool reads(first), reads(second) waits {
  let both = False();
  atomic left = &first^, right = &second^ {
    set both = band(left^.fired, right^.fired);
  }
  return both;
}

fn unlike(first: &SharedRead<CancelState>, second: &SharedRead<CancelState>) -> result: Bool reads(first), reads(second) waits {
  let seen = False();
  atomic left = &first^, right = &second^ when bxor(left^.fired, right^.fired) {
    set seen = left^.fired;
  }
  return seen;
}

fn either(work: &Shared<Bool>, stop: &SharedRead<CancelState>) -> result: unit reads(work), reads(stop) waits {
  let off = False();
  atomic item = &work^, state = &stop^ when bor(item^, state^.fired) {
    set item^ = off;
  }
  return unit;
}

fn tried(cell: &Shared<u8>, outcome: Result<u8, unit>) -> result: Result<u8, unit> reads(cell) waits {
  atomic value = &cell^ {
    let inner = propagate outcome;
    set value^ = inner;
  }
  return Ok<u8, unit>(value: 3_u8);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let first_source = std::time::cancel_source();
  let first_watch = std::time::cancel_watch(source: &first_source);
  let first = std::time::cancel_state(watch: &first_watch);
  let second_source = std::time::cancel_source();
  let second_watch = std::time::cancel_watch(source: &second_source);
  let second = std::time::cancel_state(watch: &second_watch);
  std::time::cancel_fire(source: &first_source);
  agreed(first: &first, second: &second);
  unlike(first: &first, second: &second);
  let yes = True();
  let work = shared_new::<Bool>(value: yes);
  either(work: &work, stop: &second);
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn groups_of_objects_and_their_watches_are_rewritten() {
    use crate::IrAtomicStep;
    let steps = atomic_steps(&expanded_of(GROUPS, "agreed"));
    let grouped = steps.iter().flatten().any(|step| {
        matches!(step, IrAtomicStep::Take { group, .. }
            if group.targets.len() == 2 && group.record.is_some())
    });
    assert!(
        grouped,
        "agreed takes its two states as one group: {steps:?}"
    );
    // Each false guard enters both objects in one watch record, gives up
    // what it holds, and parks.
    for (name, groups) in [("unlike", 1), ("either", 2)] {
        let steps = atomic_steps(&expanded_of(GROUPS, name));
        let steps = steps.iter().flatten().collect::<Vec<_>>();
        let begin = steps
            .iter()
            .position(|step| matches!(step, IrAtomicStep::WatchBegin { .. }))
            .unwrap_or_else(|| panic!("{name}'s watch begins: {steps:?}"));
        let watched = steps[begin..]
            .iter()
            .take_while(|step| !matches!(step, IrAtomicStep::WatchPark { .. }))
            .filter(|step| {
                matches!(
                    step,
                    IrAtomicStep::Watch {
                        record: Some(_),
                        ..
                    }
                )
            })
            .count();
        let released = steps[begin..]
            .iter()
            .take_while(|step| !matches!(step, IrAtomicStep::WatchPark { .. }))
            .filter(|step| matches!(step, IrAtomicStep::Release { watched: true, .. }))
            .count();
        assert_eq!((watched, released), (2, groups), "{name}: {steps:?}");
    }
    assert_rewritten(GROUPS, &["agreed", "unlike", "either", "tried", "main"]);
}

const MAPS: &[u8] = br#"struct Store {
  slots: ConcurrentHashMap<u8>;
  count: u64;
}

const names: Array<u8, 2> =[97_u8, 98_u8];

fn full(observed: &Option<u8>) -> result: Bool reads(observed) repeatable {
  match observed^ {
    Some(value: unused) => {
      return True();
    }
    None() => {
      return False();
    }
  }
}

fn present(slots: &Entries<u8>) -> result: u64 reads(slots.len) {
  return slots^.len;
}

fn put(store: &Shared<Store>, key: &[u8], byte: u8) -> result: unit reads(store), reads(key) waits {
  atomic s = &store^ {
    set s^.slots[key] = Some<u8>(value: byte);
  }
  return unit;
}

fn count(store: &Shared<Store>, key: &[u8]) -> result: unit reads(store), reads(key) waits {
  atomic s = &store^ {
    let slot = &s^.slots[key];
    match slot^ {
      Some(value: seen) => {
        set s^.count = s^.count +wrap 1_u64;
      }
      None() => {
      }
    }
    set slot^ = None<u8>();
  }
  return unit;
}

fn take(store: &Shared<Store>, key: &[u8]) -> result: u8 reads(store), reads(key) waits {
  let byte = 0_u8;
  atomic s = &store^ when full(observed: &s^.slots[key]) {
    match s^.slots[key] {
      Some(value: seen) => {
        set byte = seen^;
      }
      None() => {
      }
    }
    set s^.count = s^.count +wrap 1_u64;
  }
  return byte;
}

fn both(store: &Shared<Store>, first: &[u8], again: &[u8]) -> result: unit reads(store), reads(first), reads(again) waits {
  atomic s = &store^ {
    set s^.slots[first] = Some<u8>(value: 3_u8);
    set s^.slots[again] = Some<u8>(value: 9_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let slots = map_new::<u8>(capacity: 2_u64);
  let initial = Store(slots: move slots, count: 0_u64);
  let store = shared_new::<Store>(value: move initial);
  let first = &names[0_u64..1_u64];
  let again = &names[1_u64..2_u64];
  put(store: &store, key: first, byte: 5_u8);
  count(store: &store, key: first);
  both(store: &store, first: first, again: again);
  let byte = take(store: &store, key: first);
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: again);
  let counted = 0_u64;
  let sized = 0_u64;
  atomic s = &store {
    set counted = map_count::<u8>(map: &s^.slots);
    set sized = present(slots: &s^.slots[keys]);
  }
  if counted != 2_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if sized != 1_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  return std::process::exit_status(code: byte);
}
"#;

#[test]
fn map_targets_are_rewritten() {
    use crate::{IrAtomicStep, IrTableTake};
    let forms = |name: &str| {
        let steps = atomic_steps(&expanded_of(MAPS, name));
        let steps = steps.into_iter().flatten().collect::<Vec<_>>();
        let mut tables = steps
            .iter()
            .filter_map(|step| match step {
                IrAtomicStep::Table { take, .. } => Some(match take {
                    IrTableTake::Entry { .. } => "entry",
                    IrTableTake::Hold { .. } => "whole",
                }),
                _ => None,
            })
            .collect::<Vec<_>>();
        tables.sort_unstable();
        tables
    };
    // The entry of one key is locked directly, beside the rest of the state
    // where the statement reaches it; a map reached by two keys or by a key
    // set is held whole.
    assert_eq!(forms("put"), vec!["entry"]);
    assert_eq!(forms("count"), vec!["entry"]);
    assert_eq!(forms("take"), vec!["entry"]);
    assert_eq!(forms("both"), vec!["whole"]);
    assert_eq!(forms("main"), vec!["whole"]);
    assert_rewritten(MAPS, &["put", "count", "take", "both", "main"]);
    // A key formed by an expression of several instructions, evaluated
    // after the map's table is read.
    assert_rewritten(MARKS, &["mark", "unmark", "is_marked"]);
}

const MARKS: &[u8] = include_bytes!("../../../../tests/programs/unit_set.wf");

/// A guard that calls a helper over one object, which a writer's wake
/// evaluates through a callback taking the state and a local; and one over
/// an object and a cancellation state, which reads both and so gets no
/// callback.
const HELPER_GUARDS: &[u8] =
    include_bytes!("../../../../tests/programs/helper_guard_false_wakes.wf");
const TWO_OBJECT_GUARD: &[u8] =
    br#"fn fire(source: std::time::CancelSource) -> result: unit pure waits {
  std::time::cancel_fire(source: &source);
  return unit;
}

fn ready(count: &u64, fired: Bool) -> result: Bool reads(count) repeatable {
  let some = count^ > 0_u64;
  return band(some, fired);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  let counter = shared_new::<u64>(value: 1_u64);
  spawn fire(source: move source);
  atomic count = &counter, state = &stop when ready(count: count, fired: state^.fired) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn helper_guards_are_rewritten() {
    assert_rewritten(
        HELPER_GUARDS,
        &["counted_waiter", "_wake_guard_counted_waiter.0"],
    );
    assert_rewritten(TWO_OBJECT_GUARD, &["main", "_ctx_start_main.0"]);
}

/// A field of an element of one segment of a `Segments` run, read through a
/// reference and written below a `Box`, each through the segment's range.
const SEGMENTS: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/eff1-pos-segments-indexed-field-row-in-order.wf"
);

/// Measures and elements of segments below a `Box` and through a
/// reference: one measure the element's type fixes, which forms no segment.
const SEGMENT_MEASURES: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/op4-pos-segment-place-measure-and-element-test-undecided.wf"
);

/// Entries a key-set target names: one written, and one matched by
/// reference through the entries' binding.
const ENTRIES: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/eff1-pos-entries-indexed-payload-row-one-object.wf"
);

#[test]
fn segment_and_entry_elements_are_rewritten() {
    assert_rewritten(SEGMENTS, &["read_byte", "main"]);
    assert_rewritten(
        SEGMENT_MEASURES,
        &[
            "segment_length",
            "edit_segment",
            "array_element_length",
            "main",
        ],
    );
    assert_rewritten(ENTRIES, &["replace_held", "main"]);
}

/// Moves out of a `Box`'s content, of a whole cell's content and of one
/// field of it, each leaving its cell to be freed and its other parts to be
/// released.
const BOX_MOVES: &[u8] = include_bytes!("../../../../tests/programs/owned_link_cursors.wf");

/// A destructuring of a moved `Box`'s content, whose cell the move frees.
const BOX_DESTRUCTURES: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/msr3-pos-owned-descendant-measures.wf");

#[test]
fn moves_out_of_a_box_are_rewritten() {
    let cleaned = analysis_of(BOX_MOVES, "without_first")
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Take { cleanup, .. })
                if !cleanup.is_empty())
        });
    assert!(cleaned, "without_first's move leaves its cell to be freed");
    assert_rewritten(BOX_MOVES, &["without_first", "list", "main"]);
    assert_rewritten(BOX_DESTRUCTURES, &["main"]);
}

/// Entries of a map a statement holds whole: matched, written and borrowed
/// by key.
const HELD_ENTRIES: [&[u8]; 3] = [
    include_bytes!(
        "../../../../tests/conformance/cases/share-pos-map-two-keys-one-entry-one-object.wf"
    ),
    include_bytes!(
        "../../../../tests/conformance/cases/share-pos-map-count-after-writes-one-object.wf"
    ),
    include_bytes!("../../../../tests/conformance/cases/share-pos-map-clear-one-object.wf"),
];

#[test]
fn entries_of_a_held_map_are_rewritten() {
    for source in HELD_ENTRIES {
        assert_rewritten(source, &["main"]);
    }
}

/// Exits that leave an atomic statement: a return, a loop exit to a loop
/// around it, a value initializer's `give` and a propagation.
const EXITS: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/share-pos-exits-release-the-object.wf");

#[test]
fn exits_that_leave_an_atomic_statement_are_rewritten() {
    assert_rewritten(EXITS, &["early", "looped", "given", "tried", "main"]);
}

/// A guarded atomic statement every path of whose block returns, one with a
/// value it takes from its object, over a handle in a field behind a
/// reference and a read-only view of a cancellation state, whose guard calls
/// a helper with both: Firn-wf's `connection_events.input_take` (its commit
/// `.github/measure-programs.pin` names), where the two first disagreed.
const RETURNS_FROM_TWO_OBJECTS: &[u8] = br#"alias CancelSource = std::time::CancelSource;

struct InputQueue {
  chunks: Box<Ring<Box<Slots<u8>>>>;
  bytes: u64;
  ended: Bool;
}

struct Connection {
  id: u64;
  input: Shared<InputQueue>;
  stop: CancelSource;
}

fn input_ready(inbox: &InputQueue, cancelled: Bool) -> ready: Bool reads(inbox) repeatable {
  let pending = inbox^.chunks.inner.len > 0_u64;
  let ended = bor(inbox^.ended, cancelled);
  return bor(pending, ended);
}

fn input_take(connection: &Connection) -> chunk: Option<Box<Slots<u8>>> reads(connection) waits {
  let watch = std::time::cancel_watch(source: &connection^.stop);
  let cancelled = std::time::cancel_state(watch: &watch);
  atomic inbox = &connection^.input, stopped = &cancelled when input_ready(inbox: inbox, cancelled: stopped^.fired) {
    if stopped^.fired {
      return None<Box<Slots<u8>>>();
    }
    if inbox^.chunks.inner.len > 0_u64 {
      let chunk = take_front(window: &inbox^.chunks.inner);
      return Some<Box<Slots<u8>>>(value: move chunk);
    }
    return None<Box<Slots<u8>>>();
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Each return releases the places it owns before it gives up the
/// statement's groups, so a release that projects a field of a place does
/// so while the statement still holds its objects.
#[test]
fn returns_from_an_atomic_block_over_two_objects_release_before_giving_them_up() {
    for overlap in [OverlapLowering::Off, OverlapLowering::On] {
        let (expanded, _) = expanded_with(RETURNS_FROM_TWO_OBJECTS, "input_take", overlap);
        let mut released_first = 0;
        for block in &expanded.blocks {
            let mut given_up = false;
            let mut released = false;
            for instruction in &block.instructions {
                match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Atomic(
                        crate::IrAtomicStep::Release { .. },
                    )) => {
                        released_first += usize::from(released && !given_up);
                        given_up = true;
                    }
                    IrInstruction::Analysis(IrAnalysisInstruction::Release { .. }) => {
                        assert!(
                            !given_up,
                            "{overlap:?}: a release follows a group given up: {:?}",
                            block.instructions
                        );
                        released = true;
                    }
                    _ => {}
                }
            }
        }
        assert!(
            released_first > 0,
            "{overlap:?}: a return releases, then gives a group up"
        );
    }
    assert_rewritten(RETURNS_FROM_TWO_OBJECTS, &["input_take"]);
}

/// A return from an atomic statement one of whose groups its block takes in
/// a branch, behind a taken word, while an owned box is live: the box is
/// released on the return's own edge, after the test of the taken word that
/// gives up the group.
const LAZY_EXITS: &[u8] = br#"fn sink(value: Box<u64>) -> result: u64 pure {
  return 1_u64;
}

struct Pair {
  small: u8;
  wide: ConcurrentHashMap<u64>;
}

const name: Array<u8, 1> =[97_u8];

fn settle(state: &Shared<Pair>, key: &[u8], flag: Bool) -> result: u64 reads(state), reads(key) waits {
  let kept = box_new::<u64>(value: 5_u64);
  atomic s = &state^ {
    if flag {
      set s^.wide[key] = Some<u64>(value: 1_u64);
    }
    if s^.small == 0_u8 {
      return 2_u64;
    }
    set s^.small = 0_u8;
  }
  let done = sink(value: move kept);
  return done;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let wide = map_new::<u64>(capacity: 1_u64);
  let initial = Pair(small: 0_u8, wide: move wide);
  let state = shared_new::<Pair>(value: move initial);
  let yes = True();
  let settled = settle(state: &state, key: &name[0_u64..1_u64], flag: yes);
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn an_exit_through_a_lazily_taken_group_releases_on_its_edge() {
    let expanded = expanded_of(LAZY_EXITS, "settle");
    assert!(
        atomic_steps(&expanded)
            .iter()
            .flatten()
            .any(|step| matches!(step, crate::IrAtomicStep::Flag { .. })),
        "a group is taken behind a taken word"
    );
    // The return's release stays before the test that gives the group up.
    assert!(
        expanded.blocks.iter().any(|block| {
            matches!(block.terminator, crate::IrTerminator::Match { .. })
                && block
                    .instructions
                    .iter()
                    .zip(&block.origins)
                    .any(|(instruction, origin)| {
                        matches!(
                            instruction,
                            IrInstruction::Analysis(IrAnalysisInstruction::Release { .. })
                        ) && expanded.analysis.regions[origin.statement.index()].kind
                            == crate::IrRegionKind::Statement
                    })
        }),
        "a return releases before a taken word's test"
    );
    assert_rewritten(LAZY_EXITS, &["settle"]);
}

/// A `continue` that leaves an atomic statement: the loop's update block
/// comes before the blocks that give up the statement's object.
const CONTINUES: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/continue-pos-atomic-exit.wf");

#[test]
fn a_continue_that_leaves_an_atomic_statement_is_rewritten() {
    assert_rewritten(CONTINUES, &["main"]);
}

/// The entries a key set names, borrowed in a statement that holds the
/// whole map [SHARE-2], with the records numbered for them in statement
/// order.
const KEY_SET_ENTRIES: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/share-pos-map-whole-target-entries-over-set-one-object.wf"
);

#[test]
fn entries_of_a_key_set_in_a_held_map_are_rewritten() {
    assert_rewritten(KEY_SET_ENTRIES, &["main"]);
}

/// A split loop that writes the elements of an inline array kept in a slot,
/// because a range of it is formed later [PAR-2, REF-4].
const SLOT_WRITES: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/view2-pos-captured-relative-and-empty-ranges.wf"
);

#[test]
fn a_split_loop_that_writes_a_root_kept_in_a_slot_is_rewritten() {
    let program = assert_rewritten(SLOT_WRITES, &["first", "main"]);
    assert!(
        program
            .functions()
            .iter()
            .any(|function| function.synthesis == Some(crate::IrSynthesis::Chunk)),
        "the fixture's loop is split"
    );
}

/// Two split loops one after the other: the second is entered where the
/// first's placeholder stands [PAR-2].
const CONSECUTIVE_SPLITS: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/ent3-pos-s11-counted-range-run.wf");

#[test]
fn consecutive_split_loops_are_rewritten() {
    let program = assert_rewritten(CONSECUTIVE_SPLITS, &["main"]);
    let chunks = program
        .functions()
        .iter()
        .filter(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
        .count();
    assert!(
        chunks >= 2,
        "two of the fixture's loops are split: {chunks}"
    );
}

/// Two split loops one after the other whose endpoints are bindings, so that
/// no instruction stands between their placeholders: the first loop's split
/// comes first [PAR-2].
const ADJACENT_SPLITS: &[u8] = br#"fn write_twice(input: &[u64], output: &[u64], other: &[u64]) -> result: unit reads(input), writes(output), writes(other) contract {
  requires input^.len <= 1024_u64;
  requires output^.len >= input^.len;
  requires other^.len >= input^.len;
} {
  let start = 0_u64;
  let count = input^.len;
  for (i in start..count) {
    let upper = input^[i];
    set output^[i] = upper +wrap 1_u64;
  }
  for (j in start..count) {
    let lower = input^[j];
    set other^[j] = lower +wrap 2_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn adjacent_split_loops_are_rewritten() {
    let program = assert_rewritten(ADJACENT_SPLITS, &["write_twice"]);
    let chunks = program
        .functions()
        .iter()
        .filter(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
        .count();
    assert_eq!(chunks, 2, "both loops are split");
}

/// References to measure cells [MSR-1, STATE-1]: a runtime array's length, a
/// window's capacity and the length of a run in a `Box`.
const MEASURE_CELLS: [&[u8]; 2] = [
    include_bytes!(
        "../../../../tests/conformance/cases/ref1-pos-runtime-array-and-capacity-references.wf"
    ),
    include_bytes!("../../../../tests/conformance/cases/ref1-pos-boxed-measure-reference.wf"),
];

#[test]
fn references_to_measure_cells_are_rewritten() {
    assert_rewritten(MEASURE_CELLS[0], &["array_length", "slot_capacity", "main"]);
    assert_rewritten(MEASURE_CELLS[1], &["length_of", "main"]);
}

/// Elements of one page of a paged run, read, written and borrowed, and
/// places that go on below a page's element [TYPE-9, OP-4].
const PAGES: [&[u8]; 2] = [
    include_bytes!(
        "../../../../tests/conformance/cases/op4-pos-paged-page-place-test-undecided.wf"
    ),
    include_bytes!("../../../../tests/conformance/cases/op4-pos-nested-run-places-test-deleted.wf"),
];

#[test]
fn places_through_a_page_are_rewritten() {
    assert_rewritten(PAGES[0], &["edit_page", "main"]);
    assert_rewritten(PAGES[1], &["read_selected", "main"]);
}

/// The entries of a key set borrowed through a map reference outside any
/// atomic statement, with the records numbered for them in statement order
/// [SHARE-2].
const CALLEE_ENTRIES: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/share-pos-map-callee-key-and-set-one-object.wf"
);

#[test]
fn entries_of_a_key_set_through_a_map_reference_are_rewritten() {
    assert_rewritten(CALLEE_ENTRIES, &["fill", "main"]);
}

/// A split loop inside an atomic statement's block, and atomic statements
/// after it: the chunk is a function of its own, whose records start again
/// from the first [PAR-2, SHARE-2].
const SPLIT_IN_ATOMIC: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/share-pos-map-key-set-entries-one-object.wf"
);

#[test]
fn a_split_loop_in_an_atomic_statement_is_rewritten() {
    let program = assert_rewritten(SPLIT_IN_ATOMIC, &["main"]);
    assert!(
        program
            .functions()
            .iter()
            .any(|function| function.synthesis == Some(crate::IrSynthesis::Chunk)),
        "the fixture's loop is split"
    );
    // The loop reads entries of the map the statement holds whole: the chunk
    // takes and enters nothing, and reads each entry through the state.
    assert_rewritten(
        include_bytes!("../../../../tests/programs/parallel/map_read_fold.wf"),
        &["main"],
    );
}

/// Guarded calls before and after split loops in one function: each guard
/// function and each split's helpers are numbered in the order of their
/// statements [PAR-1, PAR-2].
const GUARDS_AND_SPLITS: &[u8] =
    include_bytes!("../../../../tests/programs/containers/ordered-map-program.wf");

#[test]
fn guard_functions_and_split_helpers_are_synthesized_in_statement_order() {
    let program = assert_rewritten(GUARDS_AND_SPLITS, &["ordered_test_owned_absent"]);
    let helpers = program
        .functions()
        .iter()
        .map(crate::IrFunction::name)
        .filter(|name| name.contains("ordered_test_owned_absent."))
        .collect::<Vec<_>>();
    assert!(
        helpers.iter().any(|name| name.starts_with("_par_cond_"))
            && helpers.iter().any(|name| name.starts_with("_par_split_")),
        "the function has guard functions and split helpers: {helpers:?}"
    );
}

/// Each helper a statement needs is numbered among its function's helpers
/// in the order of the statements: in `split_then_watch` the split loop's
/// splitter and chunk come before the wake callback of the atomic statement
/// after the loop, and in `guard_then_spawn` the guard function of the
/// conditional call comes before the context wrapper of the spawn after it.
#[test]
fn helpers_are_numbered_in_the_order_of_their_statements() {
    let program = rewritten(
        include_bytes!("../../driver/tests/lowering_corners/helpers_in_order.wf"),
        OverlapLowering::On,
    );
    let helpers = |parent: &str| {
        let mut numbered = program
            .functions()
            .iter()
            .map(IrFunction::name)
            .filter_map(|name| {
                let (stem, number) = name.rsplit_once('.')?;
                (name.starts_with('_') && stem.ends_with(parent)).then(|| {
                    (
                        number.parse::<u32>().expect("a helper is numbered"),
                        name.to_owned(),
                    )
                })
            })
            .collect::<Vec<_>>();
        numbered.sort();
        numbered
            .into_iter()
            .map(|(_, name)| name)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        helpers("split_then_watch"),
        [
            "_par_split_split_then_watch.0",
            "_par_chunk_split_then_watch.1",
            "_wake_guard_split_then_watch.2"
        ]
    );
    assert_eq!(
        helpers("guard_then_spawn"),
        [
            "_par_cond_guard_then_spawn.0",
            "_ctx_start_guard_then_spawn.1"
        ]
    );
}

/// A split loop in an atomic block past the block's take: the blocks of a
/// take are entered with no parameter for each binding, so the chunk still
/// gets the function's read-only reference parameters as such.
const READ_ONLY_PAST_A_TAKE: &[u8] = include_bytes!(
    "../../../../tests/conformance/cases/share-pos-map-entries-through-a-set-reference-one-object.wf"
);

#[test]
fn a_split_loop_past_a_take_keeps_read_only_reference_parameters() {
    let program = assert_rewritten(READ_ONLY_PAST_A_TAKE, &["fill"]);
    let chunk = program
        .functions()
        .iter()
        .find(|function| function.synthesis == Some(crate::IrSynthesis::Chunk))
        .expect("the fixture's loop is split");
    assert!(
        !chunk.readonly_reference_parameters.is_empty(),
        "the chunk takes read-only reference parameters"
    );
}

/// Replacing a live owner in a slot loads the old owner into a fresh value,
/// stores the new one and releases the old one, all for the same write.
#[test]
fn the_load_store_and_release_of_a_replacement_name_the_write() {
    let expanded = expanded_of(PLACES, "replaced_kept");
    let write = expanded
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins))
        .find_map(|(instruction, origin)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                declares: false, ..
            }) => Some(&expanded.analysis.nodes[origin.node.index()]),
            _ => None,
        })
        .expect("the assignment");
    let program = rewritten(PLACES, OverlapLowering::Off);
    let function = program
        .functions()
        .iter()
        .find(|function| function.name() == "replaced_kept")
        .unwrap();
    let (block, start) = function
        .blocks
        .iter()
        .find_map(|block| {
            block
                .instructions
                .windows(3)
                .position(|window| {
                    matches!(
                        window,
                        [
                            IrInstruction::Define {
                                operation: crate::IrOperation::Load { .. },
                                ..
                            },
                            IrInstruction::Store { .. },
                            IrInstruction::Drops(_),
                        ]
                    )
                })
                .map(|start| (block, start))
        })
        .expect("the replacement loads, stores and releases");
    let sites = block.sources[start..start + 3]
        .iter()
        .map(|node| node.map(|id| &function.analysis.nodes[id.index()]))
        .collect::<Vec<_>>();
    assert_eq!(sites, [Some(write); 3]);
}

/// Each map's unit seed and split are inserted together after representation.
#[test]
fn adjacent_splits_and_their_seeds_name_their_own_loops() {
    let (expanded, _) = expanded_with(ADJACENT_SPLITS, "write_twice", OverlapLowering::On);
    let loops = expanded
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins))
        .filter_map(|(instruction, origin)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::LoopSplit { .. }) => {
                Some(&expanded.analysis.nodes[origin.node.index()])
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(loops.len(), 2);
    assert_ne!(loops[0], loops[1]);
    let program = rewritten(ADJACENT_SPLITS, OverlapLowering::On);
    let function = program
        .functions()
        .iter()
        .find(|function| function.name() == "write_twice")
        .unwrap();
    let mut sites = Vec::new();
    for block in &function.blocks {
        for (at, instruction) in block.instructions.iter().enumerate() {
            if let IrInstruction::Define {
                operation: crate::IrOperation::LoopSplit { seed, .. },
                ..
            } = instruction
            {
                assert!(
                    matches!(&block.instructions[at - 1], IrInstruction::Define { result, .. } if result == seed)
                );
                for node in &block.sources[at - 1..=at] {
                    sites.push(node.map(|id| &function.analysis.nodes[id.index()]));
                }
            }
        }
    }
    assert_eq!(
        sites,
        [
            Some(loops[0]),
            Some(loops[0]),
            Some(loops[1]),
            Some(loops[1])
        ]
    );
}

/// Every call the run phase lists as a source call, and every call of a
/// guard function in place of a conditional call, carries the node of the
/// call occurrence it lowers: a call site of its function's analysis phase.
#[test]
fn every_source_call_of_the_run_phase_names_its_call_node() {
    let sites = |source: &[u8], name: &str| -> Vec<crate::NodePath> {
        let analysis = analysis_of(source, name);
        analysis
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                    Some(analysis.analysis.nodes[call.site.index()].clone())
                }
                _ => None,
            })
            .collect()
    };
    for (source, overlap, names) in [
        (
            OVERLAPS,
            OverlapLowering::On,
            &["guarded", "both", "pair", "kept_last", "kept_first"][..],
        ),
        (BASICS, OverlapLowering::Off, &["basics"][..]),
    ] {
        let sites = names
            .iter()
            .map(|name| (*name, sites(source, name)))
            .collect::<std::collections::HashMap<_, _>>();
        with_checked(source, |checked| {
            let target = TargetLayout::host().expect("the host has a layout");
            let program = rewrite_checked(&checked, overlap, target, None).expect("rewrites");
            let (mut calls, mut guard_calls) = (0, 0);
            for name in names {
                let function = program
                    .functions
                    .iter()
                    .find(|function| function.name() == *name)
                    .unwrap_or_else(|| panic!("{name} is rewritten"));
                let named = |result| {
                    let path = function.call_source(result).unwrap_or_else(|| {
                        panic!("{name}: the call defining {result:?} has no source")
                    });
                    assert!(
                        sites[name].contains(path),
                        "{name}: {path:?} is a call site of the analysis phase"
                    );
                };
                calls += function.source_calls.len();
                for call in &function.source_calls {
                    named(call.result);
                }
                for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
                    if let IrInstruction::Define {
                        result,
                        operation:
                            crate::IrOperation::Call {
                                function: callee, ..
                            },
                        ..
                    } = instruction
                        && program.functions[*callee as usize]
                            .name()
                            .starts_with("_par_cond_")
                    {
                        named(*result);
                        guard_calls += 1;
                    }
                }
            }
            assert!(calls > 0, "the fixture has source calls");
            let guarded = if overlap == OverlapLowering::On { 2 } else { 0 };
            assert_eq!(
                guard_calls, guarded,
                "guarded and both each call a guard function"
            );
        });
    }
}
