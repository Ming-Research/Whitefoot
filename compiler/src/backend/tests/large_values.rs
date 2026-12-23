//! What the host compiler makes of a module must not grow with the length of
//! an inline array. LLVM expands a first-class aggregate `load`, `store`,
//! `extractvalue` or `zeroinitializer` into one operation per element, and
//! its own passes then take quadratic time over them, so the emitter copies
//! and zeroes a large stored value by address. The expansion happens inside
//! clang, not in the emitted text, so these cases count the instructions of
//! the optimized assembly at two lengths.

use super::system::with_parallel_ir;
use super::{
    BoundedOutput, clang, compile_and_run_with, emit, emit_with_overlap, nominal_type,
    test_directory,
};
use crate::{HOST_OPTIMIZATION_ARGUMENTS, IrInstruction, IrOperation};

/// Both lengths are past every small-size expansion clang applies to a copy, a
/// fill or a stack probe, so equal programs give equal instruction counts.
const LENGTHS: [u32; 2] = [8_192, 16_384];

/// An array handed by value through a struct in a `Box`, with a reference into
/// the displaced value still in use.
const HANDED_OUT: &str = r#"struct Inner {
  c: Box<u64>;
  pad: Array<u64, @N@>;
}

struct Holder {
  b: Box<Inner>;
}

fn make(value: u64) -> result: Holder pure {
  let leaf = box_new::<u64>(value: value);
  let pad = array_filled::<u64, @N@>(value: value);
  let inner = Inner(c: move leaf, pad: pad);
  let boxed = box_new::<Inner>(value: move inner);
  return Holder(b: move boxed);
}

fn heavy(x: &u64, seed: u64) -> result: u64 pure {
  let state = seed;
  for (step in 0_u64..2000000_u64) {
    let turned = irotl(state, 13_u32);
    set state = ixor(turned, step);
  }
  return state;
}

fn stale(p: &Holder, r: &Holder, fresh: Holder) -> result: u64 writes(p) {
  let inner = &r^.b.inner;
  set p^ = move fresh;
  let one = heavy(x: &inner^.c.inner, seed: 1_u64);
  let two = heavy(x: &inner^.c.inner, seed: 2_u64);
  return ixor(one, two);
}

fn main() -> status: std::process::ExitStatus pure {
  let h = make(value: 1_u64);
  let g = make(value: 2_u64);
  let seen = stale(p: &h, r: &h, fresh: move g);
  if seen == 0_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The other ways a value is moved: parameter, result, assignment, `Box` put
/// and take, both `Option` variants, a large struct of scalars and an array of
/// a zero-byte element.
const MOVED: &str = r#"struct Empty {
}

struct S {
  c: Box<u64>;
  pad: Array<u64, @N@>;
}

struct Wide {
  a: u64;
  b: u64;
  c: u64;
  d: u64;
  e: u64;
  f: u64;
  g: u64;
  h: u64;
  i: u64;
  j: u64;
  k: u64;
  l: u64;
  m: u64;
  n: u64;
  o: u64;
  p: u64;
  q: u64;
  r: u64;
}

fn make(value: u64) -> result: S pure {
  let leaf = box_new::<u64>(value: value);
  let pad = array_filled::<u64, @N@>(value: value);
  return S(c: move leaf, pad: pad);
}

fn take(s: S) -> result: u64 pure {
  return s.pad[5_u64];
}

fn pass(a: Array<u64, @N@>) -> result: Array<u64, @N@> pure {
  return a;
}

fn keep(a: Array<Empty, @N@>) -> result: Array<Empty, @N@> pure {
  return a;
}

fn spread(v: u64) -> result: Wide pure {
  return Wide(a: v, b: v, c: v, d: v, e: v, f: v, g: v, h: v, i: v, j: v, k: v, l: v, m: v, n: v, o: v, p: v, q: v, r: v);
}

fn present(s: S) -> result: Option<S> pure {
  return Some<S>(value: move s);
}

fn absent() -> result: Option<S> pure {
  return None<S>();
}

fn main() -> status: std::process::ExitStatus pure {
  let first = make(value: 1_u64);
  let taken = take(s: move first);
  if taken != 1_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  let t = make(value: 2_u64);
  let u = make(value: 3_u64);
  set t = move u;
  for (turn in 0_u64..3_u64) {
    let v = make(value: 4_u64);
    set t = move v;
  }
  let boxed = box_new::<S>(value: move t);
  let back = move boxed.inner;
  let full = present(s: move back);
  let total = 0_u64;
  match move full {
    Some(value: inner) => {
      set total = inner.pad[5_u64];
    }
    None() => {
    }
  }
  if total != 4_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  let none = absent();
  match move none {
    Some(value: lost) => {
      return std::process::exit_status(code: 3_u8);
    }
    None() => {
    }
  }
  let seed = array_filled::<u64, @N@>(value: 9_u64);
  let same = pass(a: seed);
  if same[5_u64] != 9_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  let nothing = Empty();
  let empties = array_filled::<Empty, @N@>(value: nothing);
  let kept = keep(a: empties);
  set kept[5_u64] = Empty();
  let wide = spread(v: 7_u64);
  let copied = wide;
  if copied.r != 7_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A split loop whose helper takes a reference to a struct holding the array
/// inline beside the reduced block, so each leaf copies that ancestor.
const REDUCED: &str = r#"struct Shelf {
  pad: Array<u64, @N@>;
  flags: Box<Array<u64>>;
}

fn mark(shelf: &Shelf, at: u64) -> result: unit writes(shelf.flags) {
  if at < shelf^.flags.inner.len {
    set shelf^.flags.inner[at] = 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let pad = array_filled::<u64, @N@>(value: 3_u64);
  let cells = box_array_filled::<u64>(count: 8_u64, value: 0_u64);
  let shelf = Shelf(pad: pad, flags: move cells);
  for (row in 0_u64..262144_u64) {
    let bucket = row % 5_u64;
    mark(shelf: &shelf, at: bucket);
  }
  let count = shelf.flags.inner.len;
  if count != 8_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if shelf.flags.inner[4_u64] != 1_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if shelf.flags.inner[5_u64] != 0_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

fn at_length(source: &str, length: u32) -> Vec<u8> {
    source.replace("@N@", &length.to_string()).into_bytes()
}

/// The instruction lines of the optimized assembly of `llvm`. A clang that
/// does not finish within the program deadline fails the case.
pub(super) fn instruction_count(llvm: &str) -> usize {
    let directory = test_directory();
    let path = directory.join("module.ll");
    std::fs::write(&path, llvm).expect("write the module");
    let output = clang()
        .args(["-x", "ir"])
        .arg(&path)
        .args(HOST_OPTIMIZATION_ARGUMENTS)
        .args(["-S", "-o", "-"])
        .bounded_output()
        .expect("clang must finish within the program deadline");
    std::fs::remove_dir_all(&directory).expect("remove backend test directory");
    assert!(
        output.status.success(),
        "clang rejected emitted LLVM:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| line.starts_with(['\t', ' ']))
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with(['.', '#', ';', '@', '/']))
        .inspect(|line| println!("I{} {line}", llvm.len() % 100_000))
        .count()
}

/// Checks that both lengths give the same number of instructions and that the
/// shorter program runs correctly.
fn assert_length_free(source: &str, emit_source: fn(&[u8]) -> String) {
    let [short, long] = LENGTHS.map(|length| emit_source(&at_length(source, length)));
    assert_eq!(
        instruction_count(&short),
        instruction_count(&long),
        "instructions grow with the array length"
    );
    let output = compile_and_run_with(&short, &[]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

#[test]
fn a_handed_out_large_array_costs_no_instruction_per_element() {
    assert_length_free(HANDED_OUT, emit);
}

#[test]
fn moving_large_values_costs_no_instruction_per_element() {
    assert_length_free(MOVED, emit);
}

#[test]
fn a_split_reduction_beside_a_large_array_costs_no_instruction_per_element() {
    // The case is about the ancestor copy, so the leaf must reference its
    // block through one.
    with_parallel_ir(&at_length(REDUCED, LENGTHS[0]), |program| {
        assert!(
            program
                .functions()
                .iter()
                .flat_map(|function| function.blocks())
                .flat_map(|block| block.instructions())
                .any(|instruction| matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::IndexedReference { roots, .. },
                        ..
                    } if roots.iter().any(|root| root.path.len() > 1)
                )),
            "no leaf copies the struct above its block"
        );
    });
    // Nothing reads the copied array, so clang may drop a whole-value copy of
    // it without a trace in the counts below; the module must not ask for one.
    let module = emit_with_overlap(&at_length(REDUCED, LENGTHS[0]));
    let whole = format!("load {},", nominal_type("Shelf"));
    assert!(
        !module.contains(&whole),
        "the struct is loaded as one value"
    );
    assert_length_free(REDUCED, emit_with_overlap);
}

#[test]
fn a_handed_out_array_of_a_hundred_thousand_elements_runs() {
    let module = emit(&at_length(HANDED_OUT, 100_000));
    // Compiling under the program deadline first: the link below has none.
    instruction_count(&module);
    let output = compile_and_run_with(&module, &[]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}
