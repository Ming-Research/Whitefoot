//! The code of a split that reads nothing the permission has not compared:
//! what a leaf's copy takes from the original, what the sequential clone of a
//! splitting function leaves out, and that the copies hold every word the
//! leaves read.

use super::indexed_reductions::{observed_executable, run_observed};
use super::{emit_with_overlap, test_directory};

const PROGRAM: &[u8] = include_bytes!("../../../../tests/programs/parallel/added_reads.wf");

/// The definitions of `module` whose symbol holds `name`.
fn definitions<'m>(module: &'m str, name: &str) -> Vec<&'m str> {
    module
        .split("\ndefine ")
        .skip(1)
        .filter(|text| {
            text.split_once('(')
                .is_some_and(|(head, _)| head.contains(name))
        })
        .map(|text| text.split_once("\n}").map_or(text, |(body, _)| body))
        .collect()
}

/// The `i64` loads of `body`.
fn loads(body: &str) -> Vec<&str> {
    body.lines()
        .filter(|line| line.contains(" = load i64"))
        .collect()
}

#[test]
fn private_copies_and_call_targets_avoid_conflicting_reads() {
    let module = emit_with_overlap(PROGRAM);
    a_leaf_copies_no_word_the_helper_does_not_read(&module);
    a_rebuilt_ancestor_holds_no_scalar(&module);
    a_marked_call_enters_the_sequential_clone(&module);
}

/// A leaf's copy of a window of records takes the window's own length and
/// nothing of a record: the helper's row names one number of it.
fn a_leaf_copies_no_word_the_helper_does_not_read(module: &str) {
    let copies = definitions(module, "_par_chunk_records.")
        .into_iter()
        .filter(|body| body.contains(".measures."))
        .collect::<Vec<_>>();
    assert_eq!(copies.len(), 1, "one chunk of `records` copies a length");
    for body in copies {
        let copied = loads(body)
            .into_iter()
            .filter(|line| line.contains(".measures."))
            .collect::<Vec<_>>();
        assert_eq!(copied.len(), 1, "{copied:?}");
        assert!(
            copied[0].contains(".measures.word.0 = load i64"),
            "{copied:?}"
        );
        assert!(!body.contains(".measures.body:"), "no record is visited");
    }
}

/// The struct around a box of cells is rebuilt for a leaf with the pointer
/// alone: another iteration may be setting the number beside it.
fn a_rebuilt_ancestor_holds_no_scalar(module: &str) {
    let chunks = definitions(module, "_par_chunk_ancestor_scalar.");
    assert!(
        chunks.iter().any(|body| body.contains("store ptr %")),
        "a leaf's block is stored into the struct around it"
    );
    for body in chunks {
        let copied = body
            .lines()
            .filter(|line| {
                [" = load {", " = load %", "@llvm.mem"]
                    .iter()
                    .any(|copy| line.contains(copy))
            })
            .collect::<Vec<_>>();
        assert!(copied.is_empty(), "{copied:?}");
    }
}

/// A loop that splits around a call whose callee's split would read what
/// another iteration writes calls the callee's sequential clone, in both of
/// its own versions; a call of the same callee elsewhere enters the version
/// that splits.
fn a_marked_call_enters_the_sequential_clone(module: &str) {
    let marked = definitions(module, "_par_chunk_callee_records.");
    assert!(!marked.is_empty(), "`callee_records` splits");
    for body in marked {
        assert!(body.contains("@wf__par_seq_gated_row("), "{body}");
        assert!(!body.contains("@wf_gated_row("), "{body}");
    }
    let beside = definitions(module, "beside_records")
        .into_iter()
        .filter(|body| !body.contains("_par_seq_"))
        .collect::<Vec<_>>();
    assert!(
        beside.iter().any(|body| body.contains("@wf_gated_row(")),
        "{beside:?}"
    );
}

/// Loops whose leaves run a function that splits again over the leaf's own
/// copy, and one whose helper reads a length of an entry it computes in the
/// body. Each total is the sum of the indices the iterations added.
const FORCED: &str = r#"struct Rec {
  flags: u64;
  gate: Slots<u64, 8>;
}

fn inline_row(w: &Slots<u64, 8>, i: u64) -> result: unit writes(w[i]) contract {
  requires i < w^.len;
} {
  for (j in 0_u64..256_u64) {
    set w^[i] = w^[i] +wrap j;
  }
  return unit;
}

fn buffer_row(w: &Array<u64>, i: u64) -> result: unit writes(w[i]) contract {
  requires i < w^.len;
} {
  for (j in 0_u64..256_u64) {
    set w^[i] = w^[i] +wrap j;
  }
  return unit;
}

fn add_gated(t: &Slots<Rec, 4>, k: u64) -> result: unit reads(t[k].gate.len), writes(t[k].flags) contract {
  requires k < t^.len;
} {
  let by = t^[k].gate.len;
  set t^[k].flags = t^[k].flags +wrap by;
  return unit;
}

fn inline_outer() -> sum: u64 pure {
  let w = slots_new::<u64, 8>();
  place_back(window: &w, value: 0_u64);
  place_back(window: &w, value: 0_u64);
  for (i in 0_u64..64_u64) {
    inline_row(w: &w, i: 1_u64);
  }
  return w[1_u64];
}

fn buffer_outer() -> sum: u64 pure {
  let b = box_array_filled::<u64>(count: 8_u64, value: 0_u64);
  for (i in 0_u64..64_u64) {
    buffer_row(w: &b.inner, i: 1_u64);
  }
  return b.inner[1_u64];
}

fn gated_wrong() -> wrong: Bool pure {
  let t = slots_new::<Rec, 4>();
  for (
    k in 0_u64..4_u64,
    invariant len: t.len == k,
    invariant cap: t.cap == 4_u64
  ) {
    let gate = slots_new::<u64, 8>();
    if k == 2_u64 {
      place_back(window: &gate, value: 0_u64);
    }
    place_back(window: &gate, value: 0_u64);
    let made = Rec(flags: 0_u64, gate: move gate);
    place_back(window: &t, value: move made);
  }
  for (i in 0_u64..4096_u64) {
    let k = i % 4_u64;
    add_gated(t: &t, k: k);
  }
  let first = t[1_u64].flags != 1024_u64;
  let second = t[2_u64].flags != 2048_u64;
  return bor(first, second);
}

fn main() -> status: std::process::ExitStatus pure {
  let inline_outer_sum = inline_outer();
  if inline_outer_sum != 2088960_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  let buffer_outer_sum = buffer_outer();
  if buffer_outer_sum != 2088960_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if gated_wrong() {
    return std::process::exit_status(code: 3_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [PAR-2, PAR-4] the callee's own split reads the length of the window it is
/// given, which its row does not name, and here that window is a leaf's
/// block: a block without the length fails its bounds. The observer fills
/// each block with noise first.
#[test]
fn a_leaf_s_copy_holds_every_length_its_body_reads() {
    let directory = test_directory();
    let executable = observed_executable(
        FORCED,
        &[
            "inline_outer",
            "buffer_outer",
            "gated_wrong",
            "inline_row",
            "buffer_row",
        ],
        &directory,
    );
    let report = run_observed(&executable, false);
    assert!(
        report.contains("indexed loops=4,4,4,256,256,"),
        "each loop runs in four leaves, and so does each loop it calls: {report}"
    );
    run_observed(&executable, true);
    std::fs::remove_dir_all(directory).expect("remove forced-split artifacts");
}

/// The sequential clone of a splitting function runs its loop as it is
/// written: it reads no length for a split, and rebuilds no struct for a leaf.
#[test]
fn a_sequential_clone_reads_only_what_its_source_reads() {
    let module = emit_with_overlap(FORCED.as_bytes());
    let clones = definitions(&module, "_par_seq_");
    let rows = clones
        .iter()
        .filter(|body| {
            body.lines()
                .next()
                .is_some_and(|head| head.contains("inline_row"))
        })
        .collect::<Vec<_>>();
    assert!(!rows.is_empty(), "`inline_row` has a sequential clone");
    let read = rows.iter().flat_map(|body| loads(body)).collect::<Vec<_>>();
    assert_eq!(
        read.len(),
        1,
        "the element alone is read: {read:?}\n{rows:#?}"
    );
    for body in clones {
        assert!(!body.contains("%ancestor."), "{body}");
        assert!(!body.contains(".measures."), "{body}");
    }
}

/// One extra emission puts both entries of the same forwarding function in
/// one chunk. Only the second table has a concurrent write to a gate length.
/// [EXEC-4] applies even when the arithmetic result is unchanged.
#[test]
fn only_the_conflicting_call_through_a_wrapper_enters_its_clone() {
    let source = std::str::from_utf8(PROGRAM).expect("program source").replace(
        "fn callee_records() -> wrong: Bool pure {",
        r#"fn forward(i: u64, rows: &Slots<Rec, 16>) -> result: unit reads(rows[i].gate.len), writes(rows[i].flags) contract {
  requires i < rows^.len;
} {
  gated_row(t: rows, i: i);
  return unit;
}

fn callee_records() -> wrong: Bool pure {"#,
    );
    let source = source.replacen(
        "  let t = records_made();\n  for (i in 0_u64..16_u64) {\n    append_gate(t: &t, i: i);\n    gated_row(t: &t, i: i);",
        "  let t = records_made();\n  let stable = records_made();\n  for (i in 0_u64..16_u64) {\n    forward(i: i, rows: &stable);\n    append_gate(t: &t, i: i);\n    forward(i: i, rows: &t);",
        1,
    );
    let module = emit_with_overlap(source.as_bytes());
    assert!(!definitions(&module, "@wf__par_chunk_gated_row.").is_empty());
    let chunks = definitions(&module, "@wf__par_chunk_callee_records.");
    let [body] = chunks.as_slice() else {
        panic!("expected one outer split, got {chunks:?}");
    };
    let thunks = definitions(&module, "@wf__par_thunk__par_chunk_callee_records.");
    assert!(thunks.iter().any(|body| body.contains("@wf_forward(")));
    assert!(
        thunks
            .iter()
            .all(|body| !body.contains("@wf__par_seq_forward("))
    );
    let entries = body
        .lines()
        .filter(|line| line.contains("forward("))
        .map(|line| line.contains("@wf__par_seq_forward("))
        .collect::<Vec<_>>();
    assert_eq!(entries, [false, true], "{body}");
    let clones = definitions(&module, "@wf__par_seq_forward");
    assert!(
        clones
            .iter()
            .any(|body| body.contains("@wf__par_seq_gated_row(")),
        "{clones:?}"
    );
}
