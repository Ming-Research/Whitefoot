//! Which of two layers is given up where a split reads, before its leaves
//! run, a word the other layer writes, and that both stay where no read a
//! split adds meets a write. The program's values are checked where it runs;
//! here each shape is asked how many of its loops split and what its groups
//! hold.

use super::assert_rewritten;
use crate::lowering::rewrite::complete::{all_reached, mark_calls};
use crate::lowering::rewrite::{RewriteFailure, RewriteStop, validated_uses};
use crate::{IrFunction, IrInstruction, IrOperation, IrProgram, IrSynthesis};

const PROGRAM: &str = include_str!("../../../../../tests/programs/parallel/added_reads.wf");

/// The functions that hold what was written in `name`: itself and the chunks
/// of its loops.
fn parts<'p>(program: &'p IrProgram, name: &str) -> Vec<&'p IrFunction> {
    let chunk = format!("_par_chunk_{name}.");
    program
        .functions()
        .iter()
        .filter(|function| function.name() == name || function.name().starts_with(&chunk))
        .collect()
}

/// How many loops of `name` split.
fn splits(program: &IrProgram, name: &str) -> usize {
    parts(program, name)
        .iter()
        .filter(|function| function.synthesis == Some(IrSynthesis::Chunk))
        .count()
}

/// How many calls each overlapped group of `name` holds.
fn groups(program: &IrProgram, name: &str) -> Vec<usize> {
    parts(program, name)
        .iter()
        .flat_map(|function| function.overlaps())
        .map(|group| group.members.len())
        .collect()
}

/// The functions that the marked calls of `function` call.
fn entered<'p>(program: &'p IrProgram, function: &IrFunction) -> Vec<&'p str> {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                result,
                operation: IrOperation::Call { function: to, .. },
                ..
            } if function.sequential_calls.contains(result) => {
                Some(program.functions()[*to as usize].name())
            }
            _ => None,
        })
        .collect()
}

/// The functions that the marked calls of `name` and of its loops' chunks
/// call.
fn marked<'p>(program: &'p IrProgram, name: &str) -> Vec<&'p str> {
    parts(program, name)
        .into_iter()
        .flat_map(|function| entered(program, function))
        .collect()
}

/// The one line of the report that holds every one of `wanted`.
fn line<'p>(program: &'p IrProgram, wanted: &[&str]) -> &'p str {
    let found = program
        .actualization
        .iter()
        .filter(|line| wanted.iter().all(|part| line.contains(part)))
        .collect::<Vec<_>>();
    let [line] = found.as_slice() else {
        panic!(
            "one line holds {wanted:?}: {found:?} of {:?}",
            program.actualization
        );
    };
    line
}

/// `PROGRAM` with each `from` of `changes`, which it holds once, replaced.
fn changed(changes: &[(&str, &str)]) -> IrProgram {
    let mut source = PROGRAM.to_owned();
    for (from, to) in changes {
        assert_eq!(source.matches(from).count(), 1, "{from:?} is there once");
        source = source.replace(from, to);
    }
    assert_rewritten(source.as_bytes(), &["main"])
}

#[test]
fn splits_groups_and_calls_respect_added_reads() {
    let mut program = assert_rewritten(PROGRAM.as_bytes(), &["main"]);
    let own_row = program.functions().iter().position(|f| f.name() == "own_row").unwrap();
    for chunk in &mut program.functions {
        if chunk.name().starts_with("_par_chunk_own_windows.") {
            let mut marks = Vec::new();
            for block in chunk.blocks() {
                for instruction in block.instructions() {
                    if let IrInstruction::Define {
                        result,
                        operation: IrOperation::Call { function, .. },
                        ..
                    } = instruction
                        && *function as usize == own_row
                    {
                        marks.push(*result);
                    }
                }
            }
            chunk.sequential_calls.extend(marks);
        }
    }
    split_layers_and_reasons(&program);
    outer_loop_kept(&program);
    adjacent_groups(&program);
    copies_in_callees(&program);
    guarded_call(&program);
    nested_call(&program);
    missing_or_misplaced_mark(&program);
}

fn split_layers_and_reasons(program: &IrProgram) {
    for (name, layers) in [
        ("records", 2),
        ("records_certified", 2),
        ("replaced_box", 1),
        ("replaced_box_certified", 1),
        ("replaced_owner", 2),
        ("early_reference", 1),
        ("conditional_helper", 1),
        ("ancestor_scalar", 2),
        ("own_windows", 1),
        ("own_row", 1),
        ("window_row", 1),
        ("field_row", 1),
        ("gated_row", 1),
        ("callee_records", 1),
        ("held_row", 1),
        ("callee_boxes", 1),
        ("callee_guarded", 1),
        ("callee_nested", 2),
    ] {
        assert_eq!(
            splits(program, name),
            layers,
            "{name}: {:?}",
            program.actualization
        );
    }
    let calls = marked(program, "own_windows");
    assert!(calls.is_empty(), "own_windows serialized {calls:?}");
    for (name, read, write) in [
        (
            "replaced_box",
            "`set cells^.inner[0_u64] = cells^.inner[0_u64] +wrap x;`",
            "`set cells^ = move fresh;`",
        ),
        (
            "replaced_box_certified",
            "`set cells^.inner[0_u64] = cells^.inner[0_u64] +wrap x;`",
            "`set cells^ = move fresh;`",
        ),
        (
            "conditional_helper",
            "`add_logged(s: &s, x: x)`",
            "`place_back(window: &s.log, value: 0_u64)`",
        ),
    ] {
        let line = line(
            program,
            &[&format!("PAR split       {name}  "), "  declined: "],
        );
        for part in [
            "the split of the loop at test.wf:",
            "first reads the lengths and pointers of what",
            read,
            write,
            "may write in another iteration",
        ] {
            assert!(line.contains(part), "{part:?}: {line}");
        }
    }
    let line = line(
        program,
        &["PAR split       early_reference  ", "  declined: "],
    );
    for part in [
        "forming `&b.inner` in the loop at test.wf:",
        "loads the pointer of a Box",
        "`renew(b: &b, value: 7_u64)`",
    ] {
        assert!(line.contains(part), "{part:?}: {line}");
    }
}

/// The outer loop is the one whose own iterations differ, so it is the layer
/// that stays: its chunk holds the inner loop as it was written.
fn outer_loop_kept(program: &IrProgram) {
    for name in ["replaced_box", "conditional_helper"] {
        let split = line(
            program,
            &[&format!("PAR split       {name}  "), "  split "],
        );
        let declined = line(
            program,
            &[&format!("PAR split       {name}  "), "  declined: "],
        );
        let at = |line: &str| {
            line.split("loop at ")
                .nth(1)
                .and_then(|rest| rest.split_whitespace().next())
                .map(|path| path.split('.').count())
                .expect("a line names its loop")
        };
        assert!(at(split) < at(declined), "{split}\n{declined}");
    }
}

/// Without the write the same loops both split.
#[test]
fn nested_loops_both_split_where_nothing_writes_what_a_split_reads() {
    let unwritten = changed(&[
        (
            "      if s.log.len < s.log.cap {\n        place_back(window: &s.log, value: 0_u64);\n      }\n",
            "      set s.cells[4_u64] = 1_u64;\n",
        ),
        ("    let r = &b.inner;\n", ""),
        (
            "      if 0_u64 < r^.len {\n        set sum = r^[0_u64];\n",
            "      let r = &b.inner;\n      if 0_u64 < r^.len {\n        set sum = r^[0_u64];\n",
        ),
    ]);
    for name in ["conditional_helper", "early_reference"] {
        assert_eq!(
            splits(&unwritten, name),
            2,
            "{name}: {:?}",
            unwritten.actualization
        );
    }
}

/// A split in a callee reads the length of the window it updates, which the
/// call's row does not name: a statement beside the call that appends to that
/// window ends the group. One that appends to another window, and one that
/// writes an element, do not.
fn adjacent_groups(program: &IrProgram) {
    assert_eq!(groups(program, "append_beside_split"), [0_usize; 0]);
    // Its first group makes the two containers.
    assert_eq!(groups(program, "sibling_window"), [2, 3]);
    for call in [
        "`window_row(w: &w, i: 0_u64)`",
        "`window_row(w: &w, i: 1_u64)`",
    ] {
        let line = line(program, &["  narrowed: ", call]);
        for part in [
            "reached by",
            "first reads the length of what it updates",
            "`place_back(window: &w, value: 0_u64)`",
        ] {
            assert!(line.contains(part), "{part:?}: {line}");
        }
    }
}

/// Vary the call depth, the callee's loop and the adjacent write separately.
#[test]
fn adjacent_groups_follow_the_split_and_the_write() {
    // The same where the loop that splits is a call further down.
    let deeper = changed(&[
        (
            "fn append_beside_split() -> wrong: Bool pure {\n",
            "fn through(w: &Slots<u64, 1024>, i: u64) -> result: unit writes(w[i]) contract {\n  requires i < w^.len;\n} {\n  window_row(w: w, i: i);\n  return unit;\n}\n\nfn append_beside_split() -> wrong: Bool pure {\n",
        ),
        (
            "    window_row(w: &w, i: 0_u64);\n",
            "    through(w: &w, i: 0_u64);\n",
        ),
        (
            "    window_row(w: &w, i: 1_u64);\n",
            "    through(w: &w, i: 1_u64);\n",
        ),
    ]);
    assert_eq!(groups(&deeper, "append_beside_split"), [0_usize; 0]);
    assert_eq!(splits(&deeper, "window_row"), 1);
    // No split reads the length where the callee has no loop.
    let whole = "  for (j in 0_u64..200000_u64) {\n    let x = j *wrap 11400714819323198485_u64;\n    set w^[i] = w^[i] +wrap x;\n  }\n  return unit;\n}\n\nfn field_row(";
    let plain = changed(&[(
        whole,
        "  set w^[i] = w^[i] +wrap 1_u64;\n  return unit;\n}\n\nfn field_row(",
    )]);
    assert_eq!(groups(&plain, "append_beside_split"), [3]);
    // Two updates of two elements write no length.
    let elements = changed(&[
        (
            "    window_row(w: &w, i: 0_u64);\n    place_back(window: &w, value: 0_u64);\n",
            "    window_row(w: &w, i: 0_u64);\n",
        ),
        (
            "    invariant low: 2_u64 + i == w.len,\n",
            "    invariant low: 2_u64 == w.len,\n",
        ),
    ]);
    assert_eq!(groups(&elements, "append_beside_split"), [2]);
}

/// A copy made in a callee keeps a length or pointer of every element, where
/// the callee's row names it of one. Where another iteration writes it of
/// another element, the loop around the call splits and the call enters the
/// callee's sequential clone; a statement beside the call that writes it does
/// not overlap the call.
fn copies_in_callees(program: &IrProgram) {
    let certified = changed(&[(
        "  for (i in 0_u64..16_u64) {\n    append_gate(t: &t, i: i);\n    gated_row(",
        "  for (\n    i in 0_u64..16_u64,\n    apart(a, b) {\n    }\n  ) {\n    append_gate(t: &t, i: i);\n    gated_row(",
    )]);
    for (program, name, callee, call, write) in [
        (
            program,
            "callee_records",
            "gated_row",
            "`gated_row(t: &t, i: i)`",
            "`append_gate(t: &t, i: i)`",
        ),
        (
            &certified,
            "callee_records",
            "gated_row",
            "`gated_row(t: &t, i: i)`",
            "`append_gate(t: &t, i: i)`",
        ),
        (
            program,
            "callee_boxes",
            "held_row",
            "`held_row(t: &t, i: i)`",
            "`renew_held(t: &t, i: i)`",
        ),
    ] {
        assert_eq!(splits(program, name), 1, "{:?}", program.actualization);
        assert_eq!(marked(program, name), [callee]);
        let line = line(
            program,
            &[&format!("PAR split       {name}  "), "reached by"],
        );
        for part in [
            "  a call in it runs in order: ",
            call,
            "first reads a length or pointer of every element of what it copies",
            write,
            "in another iteration",
        ] {
            assert!(line.contains(part), "{part:?}: {line}");
        }
    }
    assert_eq!(splits(&certified, "gated_row"), 1);
    // Its one group is the two appends before the loop.
    assert_eq!(groups(program, "beside_records"), [2]);
    assert!(marked(program, "beside_records").is_empty());
    for call in [
        "`gated_row(t: &t, i: 0_u64)`",
        "`gated_row(t: &t, i: 2_u64)`",
    ] {
        let line = line(program, &["  narrowed: ", call]);
        assert!(line.contains("`append_gate(t: &t, i: 1_u64)`"), "{line}");
    }
}

/// Nothing writes a length: both layers stay.
#[test]
fn a_call_without_a_conflicting_write_keeps_its_split() {
    let unwritten = changed(&[(
        "    append_gate(t: &t, i: i);\n    gated_row(t: &t, i: i);\n    append_gate(t: &t, i: i);\n",
        "    gated_row(t: &t, i: i);\n",
    )]);
    assert_eq!(
        splits(&unwritten, "callee_records"),
        1,
        "{:?}",
        unwritten.actualization
    );
    assert!(marked(&unwritten, "callee_records").is_empty());
}

/// A call handed out under its condition is made by a guard function, whose
/// call takes the mark: what the guard calls is then reached from its own
/// sequential clone.
fn guarded_call(program: &IrProgram) {
    assert_eq!(splits(program, "callee_guarded"), 1);
    assert!(groups(program, "callee_guarded").contains(&2));
    let entered = marked(program, "callee_guarded");
    assert!(
        matches!(entered.as_slice(), [guard] if guard.starts_with("_par_cond_callee_guarded.")),
        "{entered:?}"
    );
}

/// The loop that appends marks a call in a loop nested in it: both split, and
/// the mark stands in the chunk of the inner one, which holds the call.
fn nested_call(program: &IrProgram) {
    assert_eq!(splits(program, "callee_nested"), 2);
    let chunks = parts(program, "callee_nested")
        .into_iter()
        .map(|function| entered(program, function))
        .filter(|entered| !entered.is_empty())
        .collect::<Vec<_>>();
    assert_eq!(chunks, [["gated_row"]]);
    let line = line(
        program,
        &["PAR split       callee_nested  ", "runs in order: "],
    );
    for part in ["`gated_row(t: &t, i: i)`", "`append_gate(t: &t, i: base)`"] {
        assert!(line.contains(part), "{part:?}: {line}");
    }
}

/// A mark whose call is in no chunk of its loop stops the rewrite: the call
/// would otherwise enter the version of its callee that splits.
fn missing_or_misplaced_mark(program: &IrProgram) {
    let mut chunk = parts(program, "callee_records")
        .into_iter()
        .find(|function| !function.sequential_calls.is_empty())
        .expect("the chunk of `callee_records` holds the marked call")
        .clone();
    // The chunk has its final numbering. Even a mark that was found in
    // the source must stop emission if it now names a parameter.
    let parameter = chunk.parameters()[0].0;
    let kept = chunk.sequential_calls.clone();
    chunk.sequential_calls[0] = parameter;
    let failure =
        validated_uses(&chunk).expect_err("a numbered parameter cannot select a sequential call");
    let RewriteFailure::Stop(RewriteStop::Invalid { violation, .. }) = failure else {
        panic!("unexpected failure: {failure:?}");
    };
    assert_eq!(violation.value, Some(parameter.0));
    chunk.sequential_calls[0] = kept[0];
    assert_eq!(validated_uses(&chunk), Ok(()));
    let path = chunk
        .sourced_calls()
        .into_iter()
        .find(|(_, result, _)| kept.contains(result))
        .map(|(_, _, path)| path.clone())
        .expect("the marked call has a source");
    let mut elsewhere = path.clone();
    elsewhere.components.push(0);
    for (path, found) in [(path, true), (elsewhere, false)] {
        let reached = mark_calls(&mut chunk, std::slice::from_ref(&path));
        assert_eq!(!chunk.sequential_calls.is_empty(), found);
        assert_eq!(
            all_reached(&[(path, String::new())], &reached).is_ok(),
            found
        );
    }
}

/// Shapes near the ones above whose splits read nothing another layer writes.
const KEPT: &str = r#"struct Bin {
  cells: Array<u64, 16>;
}

struct Rec {
  flags: u64;
  gate: Slots<u64, 64>;
}

fn append_gate(t: &Slots<Rec, 16>, i: u64) -> result: unit writes(t[i].gate) contract {
  requires i < t^.len;
} {
  if t^[i].gate.len < t^[i].gate.cap {
    place_back(window: &t^[i].gate, value: 0_u64);
  }
  return unit;
}

fn add_own(r: &Rec, x: u64) -> result: unit reads(r.gate.len), writes(r.flags) {
  if 0_u64 < r^.gate.len {
    set r^.flags = r^.flags +wrap x;
  }
  return unit;
}

fn own_row(r: &Rec) -> result: unit reads(r.gate.len), writes(r.flags) {
  for (j in 0_u64..200000_u64) {
    add_own(r: r, x: j);
  }
  return unit;
}

fn indexed_row(t: &Slots<Rec, 16>, i: u64) -> result: unit reads(t[i].gate.len), writes(t[i].flags) contract {
  requires i < t^.len;
} {
  let r = &t^[i];
  for (j in 0_u64..200000_u64) {
    add_own(r: r, x: j);
  }
  return unit;
}

fn add_flags(t: &Slots<Rec, 16>, i: u64, x: u64) -> result: unit writes(t[i].flags) contract {
  requires i < t^.len;
} {
  set t^[i].flags = t^[i].flags +wrap x;
  return unit;
}

fn outside_row(t: &Slots<Rec, 16>, i: u64) -> result: unit reads(t[i].gate.len), writes(t[i].flags) contract {
  requires i < t^.len;
} {
  let most = t^[i].gate.len;
  for (j in 0_u64..200000_u64) {
    let x = j *wrap most;
    add_flags(t: t, i: i, x: x);
  }
  return unit;
}

fn own_records(t: &Slots<Rec, 16>) -> result: unit writes(t) contract {
  requires t^.len == 16_u64;
} {
  for (i in 0_u64..16_u64) {
    append_gate(t: t, i: i);
    own_row(r: &t^[i]);
  }
  return unit;
}

fn indexed_records(t: &Slots<Rec, 16>) -> result: unit writes(t) contract {
  requires t^.len == 16_u64;
} {
  for (i in 0_u64..16_u64) {
    append_gate(t: t, i: i);
    indexed_row(t: t, i: i);
  }
  return unit;
}

fn outside_records(t: &Slots<Rec, 16>) -> result: unit writes(t) contract {
  requires t^.len == 16_u64;
} {
  for (i in 0_u64..16_u64) {
    append_gate(t: t, i: i);
    outside_row(t: t, i: i);
  }
  return unit;
}

fn window_row(w: &Slots<u64, 64>, i: u64) -> result: unit writes(w[i]) contract {
  requires i < w^.len;
} {
  for (j in 0_u64..200000_u64) {
    set w^[i] = w^[i] +wrap j;
  }
  return unit;
}

fn bin_row(r: &Slots<Bin, 16>, i: u64) -> result: unit writes(r[i].cells) contract {
  requires i < r^.len;
} {
  let cells = &r^[i].cells;
  for (j in 0_u64..200000_u64) {
    let k = j % 16_u64;
    set cells^[k] = cells^[k] +wrap j;
  }
  return unit;
}

fn other_window(w: &Slots<u64, 64>, v: &Slots<u64, 64>) -> result: unit writes(w), writes(v) contract {
  requires 0_u64 < w^.len;
  requires v^.len < v^.cap;
} {
  window_row(w: w, i: 0_u64);
  place_back(window: v, value: 0_u64);
  return unit;
}

fn bins(r: &Slots<Bin, 16>, made: Bin) -> result: unit writes(r) contract {
  requires 0_u64 < r^.len;
  requires r^.len < r^.cap;
} {
  bin_row(r: r, i: 0_u64);
  place_back(window: r, value: made);
  return unit;
}

fn appended(w: &Slots<u64, 64>) -> result: unit writes(w) contract {
  requires 16_u64 <= w^.len;
} {
  for (
    i in 0_u64..16_u64,
    invariant low: 16_u64 <= w^.len
  ) {
    if i == 5_u64 {
      if w^.len < w^.cap {
        place_back(window: w, value: 0_u64);
      }
    }
    window_row(w: w, i: i);
  }
  return unit;
}

fn written_element(b: &Box<Array<u64>>, out: &Array<u64, 16>) -> result: unit writes(b.inner), writes(out) contract {
  requires 2_u64 <= b^.inner.len;
} {
  for (i in 0_u64..16_u64) {
    if i == 0_u64 {
      set b^.inner[0_u64] = 7_u64;
    }
    let r = &b^.inner;
    let sum = 0_u64;
    for (j in 0_u64..200000_u64) {
      set sum = sum +wrap j;
    }
    if i == 1_u64 {
      set sum = r^[1_u64];
    }
    set out^[i] = sum;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The append is to another window; to the run of records whose inline array
/// alone the callee's leaves get private cells for; to the iteration's own
/// record, the only one the callee copies; or to one whose length the callee
/// reads itself and copies for no leaf. The other iteration writes an element
/// behind the pointer, not the pointer.
#[test]
fn a_split_beside_a_write_of_something_else_overlaps_as_before() {
    let program = assert_rewritten(KEPT.as_bytes(), &["main"]);
    for name in ["other_window", "bins"] {
        assert_eq!(
            groups(&program, name),
            [2],
            "{name}: {:?}",
            program.actualization
        );
    }
    for (name, layers) in [
        ("window_row", 1),
        ("bin_row", 1),
        ("written_element", 2),
        ("own_records", 1),
        ("indexed_records", 1),
        ("outside_row", 1),
        ("outside_records", 1),
        // The permission refuses this one: that `i` is in range rests on
        // the loop's invariant, which the iteration that appends keeps.
        ("appended", 0),
    ] {
        assert_eq!(
            splits(&program, name),
            layers,
            "{name}: {:?}",
            program.actualization
        );
    }
    for name in ["own_records", "indexed_records", "outside_records"] {
        assert!(marked(&program, name).is_empty(), "{name}");
    }
    assert!(
        !program
            .actualization
            .iter()
            .any(|line| line.contains("first read") || line.contains("loads the pointer")),
        "{:?}",
        program.actualization
    );
}
