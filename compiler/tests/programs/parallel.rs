//! Program results and host-visible parallel behavior. Compiler permissions,
//! private IR and controlled worker observations live in backend tests.

use std::process::{Command, Output};

use super::support::{
    build_program, build_program_from_fragments, build_program_with_guard_counters,
    compile_program, compile_program_with_overlap, compile_program_without_overlap,
    fixture_directory, program_permission_ledger, read_program,
};
use crate::support::run_command;
use whitefoot::{
    CompilerLimits, FragmentGranularity, OverlapLowering, SourceInput, compile_with_overlap,
    module_requires_parallel_runtime, split_module,
};

/// The recursive corpus program publishes one byte sequence whatever the
/// recursion budget cuts, and whatever width it was cut for.
///
/// `adaptive_quadrature.wf` is the corpus's one ordinary recursive component:
/// `adaptive` subdivides until its tolerance is met and hands one half of each
/// subdivision out. Under `--par` that component gets a budget-carrying
/// family, so the tree it evaluates is cut into sequential subtrees at a depth
/// the runtime takes from the pool width — a different depth at one lane than
/// at four — and `--par-recursive-frontier off` is the same program with the
/// family withheld, offering at every node. [PAR-1] fixes every value to the
/// source-order result, so none of that may move a bit, and the reference here
/// is the `--no-overlap` build, the lowering that actualizes nothing at all.
#[test]
fn the_quadrature_program_publishes_the_analytic_integral_under_each_policy() {
    use whitefoot::{
        CallGrain, CompilerLimits, OverlapLowering, RecursionBudget, SourceInput,
        compile_with_permission_ledger,
    };

    let source = include_bytes!("../../../tests/programs/adaptive_quadrature.wf");
    // Analytic Lorentz integral, independent of the program's Simpson walk.
    let exact: f64 = (0..2048)
        .map(|sample| {
            let center = 0.25 + f64::from(sample) / 4096.0;
            let width = 1.0 / 64.0;
            width * (((1.0 - center) / width).atan() - (-center / width).atan())
        })
        .sum();
    let mut reference = None;
    for (mode, omitted_leaves, workers) in [
        (OverlapLowering::Off, 0, [None].as_slice()),
        (OverlapLowering::On, 0, [None].as_slice()),
        (
            OverlapLowering::OnWithCallGrain,
            2,
            [Some("1"), Some("2"), Some("4")].as_slice(),
        ),
        (
            OverlapLowering::OnWithRecursionBudget {
                budget: RecursionBudget::Off,
                call_grain: CallGrain::WorkUnit,
                sequential_refusal: false,
            },
            2,
            [Some("1"), Some("2"), Some("4")].as_slice(),
        ),
    ] {
        let (module, ledger) = compile_with_permission_ledger(
            &[SourceInput::new("adaptive_quadrature.wf", source)],
            CompilerLimits::default(),
            mode,
        )
        .expect("the quadrature program compiles under each execution policy");
        // These observations validate that the requested controls actually
        // differ; they share the compilation needed for the program result.
        assert_eq!(
            ledger
                .iter()
                .filter(|line| line.contains("call grain: omitted offer"))
                .count(),
            omitted_leaves
        );
        let has_budget = matches!(mode, OverlapLowering::On | OverlapLowering::OnWithCallGrain);
        assert_eq!(
            module.lines().any(|line| line.starts_with("define ")
                && line.contains(" double @wf__par_budget_adaptive(")),
            has_budget
        );
        assert_eq!(
            module.contains("call i64 @wf__par_recursion_budget()"),
            has_budget
        );
        if mode == OverlapLowering::Off {
            assert!(!module_requires_parallel_runtime(&module));
        }
        let program = build_program(&crate::support::sanitized(module));
        for &width in workers {
            let output = program.run_with_workers(width);
            assert!(output.status.success(), "{mode:?}/{width:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{mode:?}/{width:?}: {output:?}");
            assert_eq!(output.stdout.len(), 64);
            let bits = std::str::from_utf8(&output.stdout).unwrap();
            let observed = f64::from_bits(u64::from_str_radix(bits, 2).unwrap());
            assert!(
                (observed - exact).abs() <= 1e-8,
                "{mode:?}/{width:?}: {observed} vs {exact}"
            );
            if let Some(bytes) = &reference {
                assert_eq!(
                    &output.stdout, bytes,
                    "{mode:?}/{width:?} moved a result bit"
                );
            } else {
                reference = Some(output.stdout);
            }
        }
    }
}

/// The migrated tree/window/spine family has independent semantic results;
/// sequential/parallel agreement alone would permit two identical mistakes.
/// Each source constructs one ordinary and one parallel image, then executes
/// one process per selected width. Scheduling-path evidence lives in compiler
/// observers, so these cases do not retry until a steal happens by chance.
#[test]
fn tree_window_and_deep_spine_preserve_their_independent_results() {
    fn mix(left: u64, right: u64) -> u64 {
        left.rotate_left(13) ^ right ^ ((u128::from(right) * 2_654_435_761) >> 64) as u64
    }
    fn fold(values: &[u64]) -> u64 {
        if values.len() == 1 {
            return values[0];
        }
        let middle = values.len() / 2;
        mix(fold(&values[..middle]), fold(&values[middle..]))
    }
    let leaves: Vec<_> = (1..=32).collect();
    let tree = fold(&leaves).to_le_bytes();
    let mut spine_values = vec![1.0009765625_f64];
    for index in 0..4_000 {
        spine_values.push(spine_values[index] * 1.0009765625);
    }
    let mut spine = spine_values[4_000];
    for &value in spine_values[..4_000].iter().rev() {
        spine += value * 0.5;
    }
    let spine = spine.to_bits().to_le_bytes();
    for (name, expected) in [
        ("parallel/tree.wf", tree),
        ("parallel/window.wf", tree),
        ("parallel/spine.wf", spine),
    ] {
        let plain = build_program(&compile_program(name));
        let output = plain.run_with_workers(Some("1"));
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert_eq!(output.stdout, expected, "{name}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
        let parallel = build_program(&compile_program_with_overlap(name));
        for workers in ["1", "2", "4", "8"] {
            let output = parallel.run_with_workers(Some(workers));
            assert_eq!(
                output.status.code(),
                Some(0),
                "{name}/{workers}: {output:?}"
            );
            assert_eq!(output.stdout, expected, "{name}/{workers}");
            assert!(output.stderr.is_empty(), "{name}/{workers}: {output:?}");
        }
        if name == "parallel/tree.wf" {
            let source = super::support::read_program(name);
            let module = whitefoot::compile_with_overlap(
                &[whitefoot::SourceInput::new(name, &source)],
                whitefoot::CompilerLimits::default(),
                whitefoot::OverlapLowering::OnWithRecursionBudget {
                    budget: whitefoot::RecursionBudget::Pinned(
                        std::num::NonZeroU8::new(2).unwrap(),
                    ),
                    call_grain: whitefoot::CallGrain::Every,
                    sequential_refusal: false,
                },
            )
            .expect("pinned-budget tree must compile");
            let pinned = build_program(&crate::support::sanitized(module));
            for workers in ["1", "4"] {
                let output = pinned.run_with_workers(Some(workers));
                assert_eq!(
                    output.status.code(),
                    Some(0),
                    "pinned/{workers}: {output:?}"
                );
                assert_eq!(output.stdout, expected);
                assert!(output.stderr.is_empty());
            }
        }
    }
}

/// Every iteration of both loops adds one to the same element: the range the
/// body cuts is `[i..i+1]` of `w = values.inner[last - i..n]`, so each call
/// names `values.inner[last]` although its endpoints alone look like a
/// per-iteration partition of `w`. The first loop forms that range at the
/// call and the second binds it first.
const SHIFTING_ORIGIN_PROGRAM: &str = r#"fn bump(output: &[u64], mark: u64) -> result: u64 writes(output) {
  let count = output^.len;
  for (x in 0_u64..count) {
    let old = output^[x];
    let next = old +wrap mark;
    set output^[x] = next;
  }
  return count;
}

fn shifted_inline(values: &Box<Array<u64>>, n: u64) -> result: unit writes(values) contract {
  requires 1_u64 <= n;
  requires n <= values^.inner.len;
} {
  let last = n - 1_u64;
  for (i in 0_u64..n) {
    let lo = last - i;
    let w = &values^.inner[lo..n];
    let hi = i + 1_u64;
    let painted = bump(output: &w^[i..hi], mark: 1_u64);
  }
  return unit;
}

fn shifted_bound(values: &Box<Array<u64>>, n: u64) -> result: unit writes(values) contract {
  requires 1_u64 <= n;
  requires n <= values^.inner.len;
} {
  let last = n - 1_u64;
  for (i in 0_u64..n) {
    let lo = last - i;
    let w = &values^.inner[lo..n];
    let hi = i + 1_u64;
    let u = &w^[i..hi];
    let painted = bump(output: u, mark: 1_u64);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let n = 200000_u64;
  let last = n - 1_u64;
  let values = box_array_filled::<u64>(count: n, value: 0_u64);
  shifted_inline(values: &values, n: n);
  if last < values.inner.len {
    let once = values.inner[last];
    if once == n {
    } else {
      return std::process::exit_status(code: 1_u8);
    }
  }
  if n <= values.inner.len {
    shifted_bound(values: &values, n: n);
  }
  if last < values.inner.len {
    let twice = values.inner[last];
    let expected = n + n;
    if twice == expected {
      return std::process::exit_status(code: 0_u8);
    }
    return std::process::exit_status(code: 2_u8);
  }
  return std::process::exit_status(code: 3_u8);
}
"#;

/// [PAR-2] a range formed from a source bound inside the loop body is no
/// proved range reference, so under the shipped `--par` policy both loops stay
/// source-ordered and no update to the shared element is lost at any width.
/// A grant here was observed to lose updates at two or more workers in every
/// run. The oracle is the source-order count, not a second build.
#[test]
fn a_range_cut_from_a_per_iteration_origin_keeps_every_update() {
    let parallel = build_program(&super::support::compile_sources_with_cli_parallel_defaults(
        &[("shifting_origin.wf", SHIFTING_ORIGIN_PROGRAM.as_bytes())],
    ));
    for workers in ["1", "2", "4", "8"] {
        let output = parallel.run_with_workers(Some(workers));
        assert_eq!(
            output.status.code(),
            Some(0),
            "workers={workers}: {output:?}"
        );
        assert!(output.stderr.is_empty(), "workers={workers}: {output:?}");
    }
}

/// What the programs below share.
const ONE_WRITER_ITEMS: &str = r#"struct Pair {
  left: u64;
  right: u64;
}

fn put(out: &u64, value: u64) -> result: unit writes(out) {
  set out^ = value;
  return unit;
}

"#;

/// Loops in which one iteration alone writes a place declared outside them,
/// by each form a body can write one, and nested loops that write a local
/// array's elements, with what source order gives for `n = 4096` and
/// `at = 3000`.
const ONE_WRITER_LOOPS: [(&str, u64, &str); 21] = [
    (
        "element",
        3000,
        r#"fn element(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 2>(value: 5_u64);
  for (i in 0_u64..n) {
    if i == at {
      set cells[0_u64] = i;
    }
  }
  return cells[0_u64];
}
"#,
    ),
    (
        "scalar_set",
        3000,
        r#"fn scalar_set(n: u64, at: u64) -> result: u64 pure {
  let last = 5_u64;
  for (i in 0_u64..n) {
    if i == at {
      set last = i;
    }
  }
  return last;
}
"#,
    ),
    (
        "scalar_call",
        3000,
        r#"fn scalar_call(n: u64, at: u64) -> result: u64 pure {
  let last = 5_u64;
  for (i in 0_u64..n) {
    if i == at {
      put(out: &last, value: i);
    }
  }
  return last;
}
"#,
    ),
    (
        "field_set",
        3007,
        r#"fn field_set(n: u64, at: u64) -> result: u64 pure {
  let pair = Pair(left: 5_u64, right: 7_u64);
  for (i in 0_u64..n) {
    if i == at {
      set pair.left = i;
    }
  }
  return pair.left +wrap pair.right;
}
"#,
    ),
    (
        "field_call",
        3007,
        r#"fn field_call(n: u64, at: u64) -> result: u64 pure {
  let pair = Pair(left: 5_u64, right: 7_u64);
  for (i in 0_u64..n) {
    if i == at {
      put(out: &pair.left, value: i);
    }
  }
  return pair.left +wrap pair.right;
}
"#,
    ),
    (
        "summed",
        6010,
        r#"fn summed(n: u64, at: u64) -> result: u64 pure {
  let total = 5_u64;
  let seen = array_filled::<u64, 1>(value: 0_u64);
  for (i in 0_u64..n) {
    if i == at {
      set total = total +wrap i;
      set seen[0_u64] = total;
    }
  }
  return total +wrap seen[0_u64];
}
"#,
    ),
    (
        "whole_array",
        3000,
        r#"fn whole_array(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 4>(value: 5_u64);
  for (i in 0_u64..n) {
    if i == at {
      set cells = array_filled::<u64, 4>(value: i);
    }
  }
  return cells[2_u64];
}
"#,
    ),
    (
        "exchanged",
        0,
        r#"fn exchanged(n: u64, at: u64) -> result: u64 pure {
  let one = slots_new::<u64, 4>();
  let two = slots_new::<u64, 4>();
  place_back(window: &one, value: 5_u64);
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &one, second: &two);
    }
  }
  return one.len;
}
"#,
    ),
    (
        "placed",
        1,
        r#"fn placed(n: u64, at: u64) -> result: u64 pure {
  let window = slots_new::<u64, 4>();
  for (i in 0_u64..n) {
    if i == at {
      if window.len < 4_u64 {
        place_back(window: &window, value: i);
      }
    }
  }
  return window.len;
}
"#,
    ),
    (
        "nested",
        3002,
        r#"fn nested(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 2>(value: 5_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          set cells[0_u64] = i +wrap r;
        }
      }
    }
  }
  return cells[0_u64];
}
"#,
    ),
    (
        "nested_call",
        3002,
        r#"fn nested_call(n: u64, at: u64) -> result: u64 pure {
  let last = 5_u64;
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          let sum = i +wrap r;
          put(out: &last, value: sum);
        }
      }
    }
  }
  return last;
}
"#,
    ),
    (
        "nested_rows",
        3007,
        r#"fn nested_rows(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 8>(value: 5_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        set cells[r] = i +wrap r;
      }
    }
  }
  return cells[7_u64];
}
"#,
    ),
    (
        "loop_in_branch",
        3007,
        r#"fn loop_in_branch(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 8>(value: 5_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      for (i in 0_u64..8_u64) {
        set cells[i] = at +wrap i;
      }
    }
  }
  return cells[7_u64];
}
"#,
    ),
    (
        "nested_field",
        3009,
        r#"fn nested_field(n: u64, at: u64) -> result: u64 pure {
  let pair = Pair(left: 5_u64, right: 7_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          let sum = i +wrap r;
          put(out: &pair.left, value: sum);
        }
      }
    }
  }
  return pair.left +wrap pair.right;
}
"#,
    ),
    (
        "nested_box",
        3002,
        r#"fn nested_box(n: u64, at: u64) -> result: u64 pure {
  let cell = box_new::<u64>(value: 5_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          set cell.inner = i +wrap r;
        }
      }
    }
  }
  return cell.inner;
}
"#,
    ),
    (
        "nested_run",
        3007,
        r#"fn nested_run(n: u64, at: u64) -> result: u64 pure {
  let cells = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        set cells.inner[r] = i +wrap r;
      }
    }
  }
  return cells.inner[7_u64];
}
"#,
    ),
    (
        "nested_window",
        1,
        r#"fn nested_window(n: u64, at: u64) -> result: u64 pure {
  let window = slots_new::<u64, 4>();
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          if window.len < 4_u64 {
            place_back(window: &window, value: i);
          }
        }
      }
    }
  }
  return window.len;
}
"#,
    ),
    (
        "three_deep",
        3008,
        r#"fn three_deep(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 8>(value: 5_u64);
  for (q in 0_u64..4_u64) {
    for (r in 0_u64..8_u64) {
      for (i in 0_u64..n) {
        if i == at {
          if q == 1_u64 {
            let sum = i +wrap r;
            set cells[r] = sum +wrap q;
          }
        }
      }
    }
  }
  return cells[7_u64];
}
"#,
    ),
    (
        "grid_local",
        14,
        r#"fn grid_local(n: u64, at: u64) -> result: u64 pure {
  let row = array_filled::<u64, 8>(value: 5_u64);
  let cells = array_filled::<Array<u64, 8>, 8>(value: row);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..8_u64) {
      set cells[r][i] = r +wrap i;
    }
  }
  return cells[7_u64][7_u64];
}
"#,
    ),
    (
        "grid_after",
        14,
        r#"fn grid_after(n: u64, at: u64) -> result: u64 pure {
  let row = array_filled::<u64, 8>(value: 5_u64);
  let cells = array_filled::<Array<u64, 8>, 8>(value: row);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..8_u64) {
      set cells[r][i] = r +wrap i;
    }
    let extra = r +wrap 1_u64;
  }
  return cells[7_u64][7_u64];
}
"#,
    ),
    (
        "straight_i",
        7,
        r#"fn straight_i(n: u64, at: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 8>(value: 5_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..8_u64) {
      if r == 2_u64 {
        set cells[i] = i;
      }
    }
  }
  return cells[7_u64];
}
"#,
    ),
];

/// Loops in which one iteration alone changes which storage a local `Box`
/// owns: by an exchange, in the body, through a reference variable or in a
/// function it calls, and by a growth that may move the storage. The owner
/// may lie in a struct or another `Box`, stand beside a sum, or be read or
/// counted through by inner loops after the change, or change in an inner loop
/// that also sums or counts. `box_placed` changes only what the owner points
/// to, and `counted_in_a_branch` counts into an array one iteration owns.
const OWNER_LOOPS: [(&str, u64, &str); 21] = [
    (
        "box_swapped",
        9,
        r#"fn box_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &one, second: &two);
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "box_certified",
        9,
        r#"fn box_certified(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  for (
    i in 0_u64..n,
    apart(a, b) {
    }
  ) {
    if i == at {
      swap(first: &one, second: &two);
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "box_aliased",
        9,
        r#"fn box_aliased(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let named = &one;
  for (i in 0_u64..n) {
    if i == at {
      swap(first: named, second: &two);
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "box_traded",
        9,
        r#"fn trade(one: &Box<u64>, two: &Box<u64>) -> result: unit writes(one), writes(two) {
  swap(first: one, second: two);
  return unit;
}

fn box_traded(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  for (i in 0_u64..n) {
    if i == at {
      trade(one: &one, two: &two);
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "run_swapped",
        9,
        r#"fn run_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let two = box_array_filled::<u64>(count: 8_u64, value: 9_u64);
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &one, second: &two);
    }
  }
  if 3_u64 < one.inner.len {
    return one.inner[3_u64];
  }
  return 1_u64;
}
"#,
    ),
    (
        "box_grown",
        64,
        r#"fn box_grown(n: u64, at: u64) -> result: u64 pure {
  let small = box_slots_new::<u64>(capacity: 1_u64);
  for (i in 0_u64..n) {
    if i == at {
      if small.inner.cap <= 64_u64 {
        grow(cell: &small, capacity: 64_u64);
      }
    }
  }
  return small.inner.cap;
}
"#,
    ),
    (
        "nested_swapped",
        9,
        r#"fn nested_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          swap(first: &one, second: &two);
        }
      }
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "swapped_then_read",
        18,
        r#"fn swapped_then_read(n: u64, at: u64) -> result: u64 pure {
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
  return cells[7_u64] +wrap one.inner;
}
"#,
    ),
    (
        "run_swapped_then_read",
        9,
        r#"fn run_swapped_then_read(n: u64, at: u64) -> result: u64 pure {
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
"#,
    ),
    (
        "swapped_beside_a_sum",
        4105,
        r#"fn swapped_beside_a_sum(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let total = 0_u64;
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &one, second: &two);
    }
    set total = total +wrap 1_u64;
  }
  return total +wrap one.inner;
}
"#,
    ),
    (
        "swapped_in_a_struct",
        9,
        r#"struct Holder {
  tag: u64;
  cell: Box<u64>;
}

fn swapped_in_a_struct(n: u64, at: u64) -> result: u64 pure {
  let first = box_new::<u64>(value: 5_u64);
  let holder = Holder(tag: 1_u64, cell: move first);
  let two = box_new::<u64>(value: 9_u64);
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &holder.cell, second: &two);
    }
  }
  return holder.cell.inner;
}
"#,
    ),
    (
        "swapped_in_a_box",
        9,
        r#"fn swapped_in_a_box(n: u64, at: u64) -> result: u64 pure {
  let first = box_new::<u64>(value: 5_u64);
  let holder = box_new::<Box<u64>>(value: move first);
  let two = box_new::<u64>(value: 9_u64);
  for (i in 0_u64..n) {
    if i == at {
      swap(first: &holder.inner, second: &two);
    }
  }
  return holder.inner.inner;
}
"#,
    ),
    (
        "swapped_through_either",
        9,
        r#"fn swapped_through_either(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let three = box_new::<u64>(value: 7_u64);
  let named = &three;
  if at < n {
    set named = &one;
  }
  for (i in 0_u64..n) {
    if i == at {
      swap(first: named, second: &two);
    }
  }
  return one.inner;
}
"#,
    ),
    (
        "nested_run_swapped",
        9,
        r#"fn nested_run_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let two = box_array_filled::<u64>(count: 8_u64, value: 9_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      if i == at {
        if r == 2_u64 {
          swap(first: &one, second: &two);
        }
      }
    }
  }
  if 3_u64 < one.inner.len {
    return one.inner[3_u64];
  }
  return 1_u64;
}
"#,
    ),
    (
        "swapped_then_counted",
        521,
        r#"fn swapped_then_counted(n: u64, at: u64) -> result: u64 pure {
  let one = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  let two = box_array_filled::<u64>(count: 8_u64, value: 9_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      swap(first: &one, second: &two);
      if 8_u64 <= one.inner.len {
        for (i in 0_u64..n) {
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
"#,
    ),
    (
        "swapped_above_two",
        18,
        r#"fn swapped_above_two(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let cells = array_filled::<u64, 8>(value: 0_u64);
  for (q in 0_u64..4_u64) {
    if q == 1_u64 {
      swap(first: &one, second: &two);
      for (r in 0_u64..8_u64) {
        for (i in 0_u64..n) {
          if i == at {
            set cells[r] = one.inner;
          }
        }
      }
    }
  }
  return cells[7_u64] +wrap one.inner;
}
"#,
    ),
    (
        "box_placed",
        1,
        r#"fn box_placed(n: u64, at: u64) -> result: u64 pure {
  let small = box_slots_new::<u64>(capacity: 4_u64);
  for (i in 0_u64..n) {
    if i == at {
      if small.inner.len < small.inner.cap {
        place_back(window: &small.inner, value: i);
      }
    }
  }
  return small.inner.len;
}
"#,
    ),
    (
        "swapped_then_summed",
        36873,
        r#"fn swapped_then_summed(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let total = 0_u64;
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      swap(first: &one, second: &two);
      for (i in 0_u64..n) {
        set total = total +wrap one.inner;
      }
    }
  }
  return total +wrap one.inner;
}
"#,
    ),
    (
        "counted_in_a_branch",
        512,
        r#"fn counted_in_a_branch(n: u64, at: u64) -> result: u64 pure {
  let hist = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    if r == 2_u64 {
      for (i in 0_u64..n) {
        let bucket = i % 8_u64;
        set hist[bucket] = hist[bucket] +wrap 1_u64;
      }
    }
  }
  return hist[3_u64];
}
"#,
    ),
    (
        "counted_and_swapped",
        4105,
        r#"fn counted_and_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let hist = array_filled::<u64, 8>(value: 0_u64);
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      let bucket = i % 8_u64;
      set hist[bucket] = hist[bucket] +wrap 1_u64;
      if i == at {
        if r == 2_u64 {
          swap(first: &one, second: &two);
        }
      }
    }
  }
  return hist[3_u64] +wrap one.inner;
}
"#,
    ),
    (
        "summed_and_swapped",
        32777,
        r#"fn summed_and_swapped(n: u64, at: u64) -> result: u64 pure {
  let one = box_new::<u64>(value: 5_u64);
  let two = box_new::<u64>(value: 9_u64);
  let total = 0_u64;
  for (r in 0_u64..8_u64) {
    for (i in 0_u64..n) {
      set total = total +wrap 1_u64;
      if i == at {
        if r == 2_u64 {
          swap(first: &one, second: &two);
        }
      }
    }
  }
  return total +wrap one.inner;
}
"#,
    ),
];

/// The program that runs `loops`: its status is one past the position of the
/// first whose result is not the one source order gives.
fn one_writer_program(loops: &[&(&str, u64, &str)]) -> String {
    let mut program = ONE_WRITER_ITEMS.to_owned();
    let mut main = String::from("fn main() -> status: std::process::ExitStatus pure {\n");
    for (at, (name, expected, source)) in (1..).zip(loops) {
        program.push_str(source);
        program.push('\n');
        main.push_str(&format!(
            "  let v{at} = {name}(n: 4096_u64, at: 3000_u64);\n  if v{at} != {expected}_u64 {{\n    return std::process::exit_status(code: {at}_u8);\n  }}\n"
        ));
    }
    program + &main + "  return std::process::exit_status(code: 0_u8);\n}\n"
}

/// [PAR-1, PAR-2] two iterations with `i == at` cannot both be, so these loops
/// may overlap. Each compiles with that lowering, and every place then holds
/// what source order leaves in it: a leaf of a split must not keep the write
/// to itself. Those that compile alone still run beside one that does not.
#[test]
fn the_write_only_one_iteration_makes_outlives_a_split_loop() {
    let mut wrong = Vec::new();
    let mut compiled = Vec::new();
    for item in &ONE_WRITER_LOOPS {
        let source = one_writer_program(&[item]);
        match compile_with_overlap(
            &[SourceInput::new("one_writer.wf", source.as_bytes())],
            CompilerLimits::default(),
            OverlapLowering::OnWithCallGrain,
        ) {
            Ok(_) => compiled.push(item),
            Err(failure) => wrong.push(format!("{} does not compile: {failure}", item.0)),
        }
    }
    let source = one_writer_program(&compiled);
    let module = super::support::compile_sources_with_cli_parallel_defaults(&[(
        "one_writer.wf",
        source.as_bytes(),
    )]);
    for name in [
        "element",
        "scalar_call",
        "field_call",
        "exchanged",
        "placed",
    ] {
        if !definition(&module, name).contains("@wf__par_split_") {
            wrong.push(format!("{name} is not split"));
        }
    }
    let program = build_program(&module);
    for workers in ["1", "4"] {
        let output = program.run_with_settings(Some(workers), &[("WF_SPLIT_WORK", "1")]);
        if output.status.code() != Some(0) || !output.stderr.is_empty() {
            let names = compiled.iter().map(|item| item.0).collect::<Vec<_>>();
            wrong.push(format!("workers={workers}, of {names:?}: {output:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-1, PAR-2] as the test above, for the owner of a `Box`: a leaf that
/// holds the owner as a value must not keep the change of it, or the function
/// goes on with storage it no longer owns. Each loop must be split, or it
/// would run in order and show nothing. Each runs in a process of its own, so
/// that one that ends it hides no other.
#[test]
fn the_box_only_one_iteration_changes_is_the_one_the_function_goes_on_with() {
    let mut wrong = Vec::new();
    for item in &OWNER_LOOPS {
        let source = one_writer_program(&[item]);
        let module = match compile_with_overlap(
            &[SourceInput::new("owner.wf", source.as_bytes())],
            CompilerLimits::default(),
            OverlapLowering::OnWithCallGrain,
        ) {
            Ok(module) => crate::support::sanitized(module),
            Err(failure) => {
                wrong.push(format!("{} does not compile: {failure}", item.0));
                continue;
            }
        };
        if !definition(&module, item.0).contains("@wf__par_split_") {
            wrong.push(format!("{} is not split", item.0));
        }
        let program = build_program(&module);
        for workers in ["1", "4"] {
            let output = program.run_with_settings(Some(workers), &[("WF_SPLIT_WORK", "1")]);
            if output.status.code() != Some(0) || !output.stderr.is_empty() {
                wrong.push(format!("{}, workers={workers}: {output:?}", item.0));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Loops and calls over the elements of one `s.all`: a map through a run
/// formed before the loop and one formed in each round, and two calls on
/// disjoint ranges. The segments have unequal lengths
/// and one is empty, and the results are read back through the segments.
const ALL_OF_SEGMENTS_PROGRAM: &str = r#"fn fill(window: &[u64], value: u64) -> result: unit writes(window) {
  let count = window^.len;
  for (j in 0_u64..count) {
    set window^[j] = value;
  }
  return unit;
}

fn map(s: &Segments<u64>) -> result: unit writes(s) {
  let all = &s^.all;
  let count = all^.len;
  for (i in 0_u64..count) {
    set all^[i] = i;
  }
  return unit;
}

fn map_formed_inside(s: &Segments<u64>, count: u64) -> result: unit writes(s) {
  for (i in 0_u64..count) {
    let all = &s^.all;
    if i < all^.len {
      set all^[i] = i;
    }
  }
  return unit;
}

fn halves(s: &Segments<u64>) -> result: unit writes(s) {
  let all = &s^.all;
  if all^.len < 200000_u64 {
    return unit;
  }
  fill(window: &all^[0_u64..100000_u64], value: 3_u64);
  fill(window: &all^[100000_u64..200000_u64], value: 5_u64);
  return unit;
}

fn wrong(run: &[u64], from: u64) -> count: u64 reads(run) {
  let count = 0_u64;
  let size = run^.len;
  for (j in 0_u64..size) {
    let expected = from +wrap j;
    if run^[j] != expected {
      set count = count +wrap 1_u64;
    }
  }
  return count;
}

fn element(s: &Segments<u64>, segment: u64, at: u64) -> value: u64 reads(s) {
  if segment < s^.len {
    if at < s^[segment].len {
      return s^[segment][at];
    }
  }
  return 999_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let lengths = box_array_filled::<u64>(count: 4_u64, value: 70000_u64);
  set lengths.inner[0_u64] = 3_u64;
  set lengths.inner[1_u64] = 0_u64;
  set lengths.inner[3_u64] = 129997_u64;
  let s = box_segments_filled::<u64>(lengths: &lengths.inner[0_u64..4_u64], value: 0_u64);
  halves(s: &s.inner);
  let left = element(s: &s.inner, segment: 3_u64, at: 29996_u64);
  let right = element(s: &s.inner, segment: 3_u64, at: 29997_u64);
  if left != 3_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if right != 5_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  map(s: &s.inner);
  if s.inner.len == 4_u64 {
    let bad = wrong(run: &s.inner[3_u64], from: 70003_u64);
    if bad != 0_u64 {
      return std::process::exit_status(code: 3_u8);
    }
  }
  halves(s: &s.inner);
  map_formed_inside(s: &s.inner, count: 200000_u64);
  if s.inner.len == 4_u64 {
    let bad = wrong(run: &s.inner[2_u64], from: 3_u64);
    if bad != 0_u64 {
      return std::process::exit_status(code: 4_u8);
    }
  }
  let last = element(s: &s.inner, segment: 3_u64, at: 129996_u64);
  if last != 199999_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [OWN-7, REF-4, PAR-1, PAR-2] one formation of `s.all` is one run, so the
/// parallel lowering may split a loop over its elements and overlap two calls
/// on its parts. The results are the sequential ones on every worker count.
#[test]
fn loops_and_calls_over_one_run_of_all_segments_keep_their_results() {
    let parallel = build_program(&super::support::compile_sources_with_cli_parallel_defaults(
        &[("all_of_segments.wf", ALL_OF_SEGMENTS_PROGRAM.as_bytes())],
    ));
    for workers in ["1", "2", "4", "8"] {
        let output = parallel.run_with_workers(Some(workers));
        assert_eq!(
            output.status.code(),
            Some(0),
            "workers={workers}: {output:?}"
        );
        assert!(output.stderr.is_empty(), "workers={workers}: {output:?}");
    }
}

/// One ordinary and one parallel build cover the real default-grain fold and
/// unhooked runtime reports. The reference is independent Rust arithmetic.
#[test]
fn range_fold_preserves_bytes_and_ordinary_runtime_reports() {
    let expected = (0_u64..400_000)
        .fold(0_u64, |sum, seed| {
            let mixed = (0..24).fold(seed, |state, _| {
                (state.rotate_left(27) ^ state.wrapping_mul(6364136223846793005))
                    .wrapping_add(1442695040888963407)
            });
            sum.wrapping_add(mixed)
        })
        .to_le_bytes();
    let plain = build_program(&compile_program("parallel/range_fold.wf"));
    let reference = plain.run_with_workers(Some("1"));
    assert!(reference.status.success());
    assert_eq!(reference.stdout, expected);
    assert!(reference.stderr.is_empty());
    let parallel = build_program(&compile_program_with_overlap("parallel/range_fold.wf"));
    for workers in [None, Some("0"), Some("1"), Some("2"), Some("4"), Some("8")] {
        let output = parallel.run_with_workers(workers);
        assert!(output.status.success(), "workers={workers:?}: {output:?}");
        assert_eq!(output.stdout, expected, "workers={workers:?}");
        assert!(output.stderr.is_empty());
    }
    for workers in ["1", "4"] {
        for report in ["0", "1", "2"] {
            let output = parallel.run_with_settings(
                Some(workers),
                &[("WF_SPLIT_WORK", "60000"), ("WF_SCHED_REPORT", report)],
            );
            assert!(output.status.success(), "{output:?}");
            assert_eq!(output.stdout, expected);
            if report == "2" {
                let text = String::from_utf8_lossy(&output.stderr);
                // On Linux a program that runs contexts also reports its
                // threads' wait for a processor, on a line of its own.
                let (waited, rest): (Vec<_>, Vec<_>) = text
                    .lines()
                    .partition(|line| line.starts_with("waited: us="));
                assert_eq!(
                    waited.len(),
                    usize::from(cfg!(target_os = "linux")),
                    "{text}"
                );
                assert_eq!(rest.len(), 1, "{text}");
                assert!(
                    rest[0].starts_with(&format!("compute: threads={workers} ")),
                    "{text}"
                );
                let started = if workers == "1" { "0" } else { "3" };
                assert!(
                    text.contains(&format!("workers_started={started} ")),
                    "{text}"
                );
            } else {
                assert!(output.stderr.is_empty(), "{output:?}");
            }
        }
    }
    let disabled = parallel.run_with_settings(Some("4"), &[("WF_SPLIT_WORK", "0")]);
    assert!(disabled.status.success());
    assert_eq!(disabled.stdout, expected);
    for (name, value, expected_error) in [
        (
            "WF_SCHED_REPORT",
            "3",
            "whitefoot scheduler: WF_SCHED_REPORT must be an integer from 0 through 2\n",
        ),
        (
            "WF_SPLIT_WORK",
            "no",
            "whitefoot scheduler: WF_SPLIT_WORK must be an integer from 0 through 1000000000\n",
        ),
    ] {
        let output = parallel.run_with_settings(Some("4"), &[(name, value)]);
        assert_eq!(output.status.code(), Some(1));
        assert!(
            output.stdout.is_empty(),
            "configuration must be refused before WF output"
        );
        assert_eq!(String::from_utf8_lossy(&output.stderr), expected_error);
    }
}

/// The parallel lowering linked from the link fragments a modular build
/// splits it into [MOD-8] publishes the same results: its thunks, recursion
/// budget entries and runtime fallbacks each keep one definition across the
/// fragment boundaries.
#[test]
fn layout_linked_from_its_fragments_preserves_both_results() {
    let expected = b"420a993efa7437a1 41fa962893d45299\n";
    let llvm = compile_program_with_overlap("par_layout.wf");
    for granularity in [FragmentGranularity::Function, FragmentGranularity::Module] {
        let program = build_program_from_fragments(&llvm, granularity);
        for workers in [None, Some("1"), Some("2")] {
            let output = program.run_with_workers(workers);
            assert!(
                output.status.success(),
                "{granularity:?} workers={workers:?}: {output:?}"
            );
            assert_eq!(
                output.stdout, expected,
                "{granularity:?} workers={workers:?}"
            );
            assert!(
                output.stderr.is_empty(),
                "{granularity:?} workers={workers:?}"
            );
        }
    }
}

/// Each fold overwrites its prior output without reading it. The former
/// 800-pass fixture published only the final exactly representable seed
/// (16 + 799/16 = 65.9375). Check both complete established result words.
#[test]
fn layout_preserves_both_results_without_benchmark_repetition() {
    let expected = b"420a993efa7437a1 41fa962893d45299\n";
    let plain = build_program(&compile_program("par_layout.wf"));
    let output = plain.run_with_workers(Some("1"));
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, expected);
    assert!(output.stderr.is_empty());
    let parallel = build_program(&compile_program_with_overlap("par_layout.wf"));
    for workers in [None, Some("1"), Some("2"), Some("4")] {
        let output = parallel.run_with_workers(workers);
        assert!(output.status.success(), "workers={workers:?}: {output:?}");
        assert_eq!(output.stdout, expected, "workers={workers:?}");
        assert!(output.stderr.is_empty());
    }
}

/// [SHARE-1, SHARE-3] sixteen contexts adding to one counter, and producers
/// and consumers passing values through one guarded queue, reach the sums
/// every order of their atomic statements gives, on one driver and on four.
/// On Linux four drivers run the contexts on four threads, so an atomic
/// statement that did not hold its object alone would lose increments or
/// deliver a value twice; a host without a kernel completion ring runs one
/// driver whatever `WF_DRIVERS` asks [PRE-2], so there both settings check
/// only the one-driver orders. The program names the first wrong sum in its
/// status.
#[test]
fn shared_objects_keep_every_update_on_one_driver_and_on_four() {
    let program = build_program(&compile_program("shared_objects.wf"));
    for drivers in ["1", "4"] {
        for round in 0..3 {
            let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
            assert_eq!(
                output.status.code(),
                Some(0),
                "drivers {drivers}, round {round}: {output:?}"
            );
        }
    }
}

/// A multi-statement guard with an if, match and nested helper call captures
/// each sequence separately. The writer changes an unrelated field before
/// advancing written; refusing that relevant write leaves both contexts
/// waiting and fails the shared harness's deadline/progress check. The C
/// guard test separately guarantees registration before each false/true
/// write; these source rendezvous do not expose watch-registration timing.
#[test]
fn full_helper_guard_callbacks_admit_relevant_writes_on_one_driver_and_on_two() {
    let llvm = compile_program("helper_guard_wake.wf");
    assert!(
        llvm.as_str().contains(".wake_filter("),
        "a multi-statement helper guard must register a callable filter"
    );
    let fragments = split_module(&llvm, FragmentGranularity::Function)
        .expect("the guard callback remains splittable with its dependencies");
    let registration = fragments
        .iter()
        .find(|fragment| {
            fragment
                .lines()
                .any(|line| line.contains("store ptr @") && line.contains(".wake_filter,"))
        })
        .expect("one fragment registers the full guard callback");
    let adapter_symbol = registration
        .lines()
        .find_map(|line| {
            let (_, rest) = line.split_once("store ptr @")?;
            let (symbol, _) = rest.split_once(", ptr ")?;
            symbol.ends_with(".wake_filter").then_some(symbol)
        })
        .expect("the registration stores the callback function pointer");
    assert!(
        registration.lines().any(|line| {
            line.starts_with("declare ") && line.contains(&format!("@{adapter_symbol}("))
        }),
        "registration records its function-pointer dependency: {registration}"
    );
    let adapter = fragments
        .iter()
        .find(|fragment| {
            fragment.lines().any(|line| {
                line.starts_with("define ") && line.contains(&format!("@{adapter_symbol}("))
            })
        })
        .expect("the adapter has a definition in its own function fragment");
    let thunk_symbol = adapter_symbol
        .strip_suffix(".wake_filter")
        .expect("adapter names its guard thunk");
    assert!(
        adapter.lines().any(|line| {
            line.starts_with("declare ") && line.contains(&format!("@{thunk_symbol}("))
        }) && adapter.contains(&format!("call i1 @{thunk_symbol}(")),
        "adapter records and calls its guard thunk dependency: {adapter}"
    );
    let program = build_program(&llvm);
    for drivers in ["1", "2"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
        assert!(output.stdout.is_empty(), "drivers {drivers}: {output:?}");
        assert!(output.stderr.is_empty(), "drivers {drivers}: {output:?}");
    }
}

/// Count actual false re-parks, including the lowering and emitted guard.
/// The helper has an early return and an Option match; its notice stays None,
/// so it equals the inline comparison for every state this witness reaches.
/// On one driver, the FIFO launch queue runs the waiter before the writer; the
/// handoff monitor's clock stands still, so neither child is asked to yield
/// first, however long the host holds a run. The existing test clock makes the
/// waiter older than the guard-turn threshold before the first write. With an
/// absent filter, every unrelated write therefore reserves the object for the
/// waiter: the writer's next acquisition must wait until the waiter has retried
/// false and parked. Before helper-guard callbacks, the helper call had no
/// derived filter and reported eight false re-parks and nine wakes; with the
/// callback, the helper reports zero and one, as the inline filter does. No
/// sleep, elapsed host time, callback-specific API or synthetic counter selects
/// this result. Checking one wake also rejects a run that never registered the
/// waiter before the final write made it ready. Argument count includes
/// argv[0]. Distinct successful statuses (4 for inline, 0 for helper) verify
/// mode selection independently of the counters; selecting inline in both runs
/// must fail even when both counter reports would pass.
#[test]
fn helper_and_inline_guards_avoid_false_reparks_after_unrelated_writes() {
    let llvm = compile_program("helper_guard_false_wakes.wf");
    let clock = r#"
#include <stdatomic.h>
#include <stdint.h>

uint64_t wf__guard_clock_ns(void) {
    static _Atomic uint64_t now = UINT64_C(1);
    return atomic_fetch_add_explicit(&now, UINT64_C(2000000), memory_order_relaxed);
}

uint64_t wf__monitor_clock_ns(void) { return 1; }
"#;
    let program = build_program_with_guard_counters(&llvm, clock);
    let modes: [(&str, &[&[u8]], i32); 2] = [("inline", &[b"inline"], 4), ("helper", &[], 0)];
    for (mode, arguments, expected_status) in modes {
        let output =
            program.run_with_settings_and_arguments(None, &[("WF_DRIVERS", "1")], arguments);
        assert_eq!(
            output.status.code(),
            Some(expected_status),
            "{mode}: selected guard and completed writes: {output:?}"
        );
        assert!(output.stdout.is_empty(), "{mode}: {output:?}");
        let stderr = std::str::from_utf8(&output.stderr).expect("guard diagnostics are UTF-8");
        let reports = stderr
            .lines()
            .filter_map(|line| line.strip_prefix("guard_counters,"))
            .collect::<Vec<_>>();
        assert_eq!(
            reports.len(),
            1,
            "{mode}: one real counter report: {stderr}"
        );
        let counters = reports[0]
            .split(',')
            .map(|field| field.parse::<u64>().expect("guard counter is an integer"))
            .collect::<Vec<_>>();
        assert_eq!(counters.len(), 4, "{mode}: counter report shape: {stderr}");
        assert_eq!(counters[1], 0, "{mode}: no false re-parks: {stderr}");
        assert_eq!(
            counters[0], 1,
            "{mode}: only the final write wakes: {stderr}"
        );
    }
}

/// [SHARE-1, SHARE-2] sixteen contexts hold the only handles to one counter
/// and add to it through statements that count no handle of their own, since
/// no block writes or moves the handle place it was read from. Each context
/// releases its handle while the others' statements run, and every statement
/// makes and releases another object, which can reuse a released object's
/// storage. The counter must live until its last handle is released: an
/// earlier release loses increments to those objects or faults, and the
/// program's status names a wrong highest count.
#[test]
fn shared_objects_outlive_statements_while_other_contexts_release_handles() {
    run_on_one_driver_and_on_four("shared_handle_release.wf", 3);
}

/// [SHARE-1, PROV-6] objects whose states are linear, on one driver and on
/// four: two running contexts take `nodrop` tickets out of one queue, three
/// take turns with one `nodrop` pen outside their atomic statements, and the
/// handle whose `shared_close` is last receives each state and consumes it.
/// Statements that did not hold the object alone would lose a stroke or
/// redeem a ticket twice, and a close that took the state early would lose a
/// count; the program's status names the first wrong count.
#[test]
fn linear_states_pass_between_running_contexts() {
    run_on_one_driver_and_on_four("linear_shared_states.wf", 3);
}

/// [SHARE-1, PROV-6] three running contexts take turns with one `WriteFile`
/// parked in the one-slot window that is a shared object's linear state, on
/// one driver and on four: each turn takes the file out in an atomic
/// statement, appends a five-byte record in two host writes outside every
/// statement, and puts it back, and the handle that ends last receives the
/// file and closes it. The program's status covers what it can count itself;
/// this test reads the log it left, which is the independent oracle for the
/// rest: two contexts holding the file at once would interleave the halves of
/// their records, and a lost turn or a turn counted twice changes a count.
#[test]
fn contexts_take_turns_appending_to_one_parked_file() {
    let program = build_program(&compile_program("linear_shared_file_turns.wf"));
    for drivers in ["1", "4"] {
        for round in 0..3 {
            let directory = fixture_directory();
            let mut command = Command::new(program.executable());
            command
                .current_dir(directory.path())
                .env_remove("WF_WORKERS")
                .env_remove("WF_IO_NO_NATIVE_RING")
                .env("WF_DRIVERS", drivers);
            let output = run_command(&mut command);
            assert_eq!(
                output.status.code(),
                Some(0),
                "drivers {drivers}, round {round}: {output:?}"
            );
            let log = std::fs::read(directory.path().join("aof")).expect("the program's log");
            assert_eq!(
                log.len(),
                (100 + 200 + 300) * 5,
                "drivers {drivers}, round {round}: a record is five bytes"
            );
            let mut counts = [0usize; 3];
            for record in log.chunks(5) {
                let letter = record[0];
                assert!(
                    matches!(letter, b'a'..=b'c') && record == [letter, b'(', letter, b')', b'\n'],
                    "drivers {drivers}, round {round}: a record that two writers shared: {record:?}"
                );
                counts[usize::from(letter - b'a')] += 1;
            }
            assert_eq!(counts, [100, 200, 300], "drivers {drivers}, round {round}");
        }
    }
}

/// [EFF-2, PAR-1] a function forms a reference below one parameter's `Box`,
/// replaces the whole owner through another parameter for the same place, and
/// passes the reference on, in ordinary calls and in calls handed to other
/// workers, to a callee that reads nothing through it. Reading a pointer to
/// form that reference would read storage the replacement freed, which a run
/// built for a sanitizer reports.
#[test]
fn a_reference_nothing_reads_through_is_formed_without_reading_freed_storage() {
    let name = "unused_reference_handed_out.wf";
    let plain = build_program(&compile_program(name));
    let parallel = build_program(&compile_program_with_overlap(name));
    for (program, workers) in [(&plain, None), (&parallel, Some("4"))] {
        let output = program.run_with_settings(workers, &[]);
        assert_eq!(output.status.code(), Some(0), "{workers:?}: {output:?}");
    }
}

/// [EFF-2, PAR-1] the same for a reference that a self tail call, a branch, a
/// loop, a loop in a loop and a guarded call pass on, each after the owner it
/// was formed below is replaced through another parameter.
#[test]
fn an_unused_reference_is_passed_on_by_every_route_without_reading_freed_storage() {
    let name = "unused_reference_routes.wf";
    let plain = build_program(&compile_program(name));
    let parallel = build_program(&compile_program_with_overlap(name));
    for (program, workers) in [(&plain, None), (&parallel, Some("4"))] {
        let output = program.run_with_settings(workers, &[]);
        assert_eq!(output.status.code(), Some(0), "{workers:?}: {output:?}");
    }
}

/// Runs one program on one driver and on four, `rounds` times each, and
/// requires status 0, which each program gives only when every count it
/// checks is the one every order of its atomic statements gives.
fn run_on_one_driver_and_on_four(name: &str, rounds: usize) {
    let program = build_program(&compile_program(name));
    for drivers in ["1", "4"] {
        for round in 0..rounds {
            let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{name}: drivers {drivers}, round {round}: {output:?}"
            );
        }
    }
}

/// [PAR-1, SHARE-1] a pure function builds and releases a key set on every
/// iteration of a loop the parallel lowering splits over compute workers,
/// and the sum after checking insertion indices is the sequential one on
/// every worker count. Key set memory kept per driver number, which every compute
/// worker shares with driver 0, corrupted the sets and faulted in every run.
#[test]
fn key_sets_built_on_compute_workers_keep_their_contents() {
    let parallel = build_program(&compile_program_with_overlap("parallel/key_sets.wf"));
    for workers in [Some("1"), Some("4"), Some("8")] {
        let output = parallel.run_with_workers(workers);
        assert!(output.status.success(), "workers={workers:?}: {output:?}");
    }
}

/// The computation of one statement in `meta_commit_overlap.wf` and
/// `meta_commit_held.wf`, in nanoseconds: both programs run until the
/// monotonic clock has advanced this far, whatever the host's load. It is
/// two hundred milliseconds so that a start delay of the second context on a
/// loaded hosted runner stays a fraction of it; the criterion below tolerates
/// one of up to 100 ms.
const META_COMMIT_COMPUTATION: u64 = 200_000_000;

/// The rounds the overlap case may use, each running the overlapping program
/// and then its control.
const META_COMMIT_ROUNDS: usize = 5;

/// The driver count [PRE-2] gives both programs under `WF_DRIVERS=2`: two on
/// Linux, whose kernel completion ring every CI Linux host provides, and one
/// on a host without that ring, macOS and Windows among them, where the
/// runtime runs every context on one driver whatever `WF_DRIVERS` asks
/// (`wf_driver_select_count` in `compiler/src/backend/completion/bridge.c`).
/// A Linux host without io_uring fails the cases below at this count, which
/// names the reason, instead of passing with the overlap unchecked.
const META_COMMIT_DRIVERS: u64 = if cfg!(target_os = "linux") { 2 } else { 1 };

/// The nanoseconds and the driver count a meta-commit program printed, as
/// the two lines of its standard output.
fn meta_commit_output(output: &Output) -> (u64, u64) {
    let text = std::str::from_utf8(&output.stdout).expect("decimal output");
    let body = text
        .strip_suffix('\n')
        .expect("the driver line ends in a newline");
    let (elapsed, drivers) = body
        .split_once('\n')
        .expect("a duration line and then a driver line");
    (
        elapsed.parse().expect("a decimal duration"),
        drivers.parse().expect("a decimal driver count"),
    )
}

/// [SHARE-1, SHARE-2, SHARE-3] two atomic statements that name different keys
/// of one shared map and the same Meta object, and reach Meta only after a
/// computation, compute at the same time on two drivers and exclude one
/// another only at the commit to Meta (compiler/waiting-contexts/state-locks,
/// which takes a shared object at its first use in the block). The program
/// also fails a log whose sequence numbers are not 0 and 1 in log order, a
/// replayed log that differs from the final table (statuses 1 to 3), and a
/// run shorter than one computation (status 5), which a skipped computation
/// would give.
///
/// The duration is judged against the control `meta_commit_held.wf` measured
/// in the same test, never against a fixed bound, because a loaded hosted
/// runner can delay the start of the second context by a time that only the
/// load decides. With computation C, a run that overlaps takes C plus that
/// delay and a run that excludes takes at least 2C plus it, and the delay
/// moves both alike. Each round runs the overlapping program and then the
/// control, and the case passes once the best overlapping run of the rounds
/// so far (1) is shorter than 1.8 C, which no serialized run reaches because
/// it takes at least 2 C, and (2) is shorter than the best control run by
/// more than C / 2, half of the difference C an overlap leaves. A repeat
/// cannot hide a lock held through the computation: every run of it takes at
/// least 2 C and fails (1). The control takes its sequence number from Meta
/// before its computation, so Meta is held through it, and every control run
/// must take at least 1.8 C (the program's own status 4 floor); on two drivers
/// this shows that the criterion separates the two lock timings.
///
/// The duration is judged only where the programs report two drivers. One
/// driver runs a context until it suspends, and a statement's block never
/// suspends, so there the two statements run one after the other whatever
/// their locks and the duration says nothing about lock timing; the case
/// then checks both programs' states in one round and the driver count.
#[test]
fn statements_on_different_keys_compute_together_and_meet_only_at_the_meta_commit() {
    let overlap = build_program(&compile_program("meta_commit_overlap.wf"));
    let held = build_program(&compile_program("meta_commit_held.wf"));
    assert_overlap_until_the_meta_commit(&overlap, &held);
}

/// The criterion above, over the two programs.
fn assert_overlap_until_the_meta_commit(
    overlap: &super::support::CompiledProgram,
    held: &super::support::CompiledProgram,
) {
    let mut overlap_best = u64::MAX;
    let mut held_best = u64::MAX;
    let mut rounds = Vec::new();
    for _ in 0..META_COMMIT_ROUNDS {
        let output = overlap.run_with_settings(None, &[("WF_DRIVERS", "2")]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "meta_commit_overlap.wf: {output:?}"
        );
        let (overlap_elapsed, overlap_drivers) = meta_commit_output(&output);
        assert_eq!(
            overlap_drivers, META_COMMIT_DRIVERS,
            "meta_commit_overlap.wf driver count: {output:?}"
        );
        let output = held.run_with_settings(None, &[("WF_DRIVERS", "2")]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "meta_commit_held.wf: {output:?}"
        );
        let (held_elapsed, held_drivers) = meta_commit_output(&output);
        assert_eq!(
            held_drivers, META_COMMIT_DRIVERS,
            "meta_commit_held.wf driver count: {output:?}"
        );
        if META_COMMIT_DRIVERS < 2 {
            return;
        }
        rounds.push((overlap_elapsed, held_elapsed));
        overlap_best = overlap_best.min(overlap_elapsed);
        held_best = held_best.min(held_elapsed);
        let cannot_be_serialized = overlap_best < META_COMMIT_COMPUTATION * 9 / 5;
        let beats_the_control = overlap_best + META_COMMIT_COMPUTATION / 2 < held_best;
        if cannot_be_serialized && beats_the_control {
            return;
        }
    }
    panic!(
        "no best overlapping run was under 1.8 computations and more than half a \
         computation under the best control run; (overlap, control) ns per round: {rounds:?}"
    );
}

/// Requested overlap must preserve the histogram and signed-extrema oracle.
/// This is the unmodified runtime policy and its sequential twin. The backend
/// indexed split test separately forces and observes the private-buffer path.
#[test]
fn indexed_histogram_and_extrema_preserve_sequential_results() {
    for path in [
        "parallel/indexed_reductions.wf",
        "parallel/indexed_marks_fields.wf",
        "parallel/indexed_calls.wf",
    ] {
        let plain = build_program(&compile_program(path));
        let reference = plain.run_with_workers(Some("1"));
        assert_eq!(reference.status.code(), Some(0), "{reference:?}");
        assert!(reference.stderr.is_empty());
        let parallel = build_program(&compile_program_with_overlap(path));
        for workers in ["1", "4"] {
            let output = parallel.run_with_workers(Some(workers));
            assert_eq!(output.status.code(), Some(0), "{workers}: {output:?}");
            assert_eq!(output.stdout, reference.stdout);
            assert!(output.stderr.is_empty(), "{workers}: {output:?}");
        }
    }
}

/// [PAR-1, WAIT-2] an outer loop whose iterations own their elements overlaps
/// together with its inner accumulations, under each of the eleven admitted
/// operations, in the storage and call shapes the program names, with dense
/// private cells and with private copies of the owner. The program compares
/// with values from arithmetic, so no sequential build is needed beside it, and
/// its exit code names the first wrong shape. A join that writes an element its
/// leaf left alone gives a wrong value only in some runs; the ThreadSanitizer
/// run of the corpus is to report the race.
#[test]
fn nested_accumulations_of_every_operation_keep_their_values() {
    let program = build_program(&compile_program_with_overlap(
        "parallel/nested_indexed_rows.wf",
    ));
    for workers in ["1", "4"] {
        let output = program.run_with_workers(Some(workers));
        assert_eq!(output.status.code(), Some(0), "{workers}: {output:?}");
        assert!(output.stderr.is_empty(), "{workers}: {output:?}");
    }
}

/// [PAR-1, PAR-2] a split reads lengths and `Box` pointers before its leaves
/// run, which no statement of the source does there. Each shape of the program
/// has such a read beside a write of another iteration or statement, or what
/// looks like one. Its values come from arithmetic and its exit code names the
/// first wrong shape. The values are right in most runs with the race too: the
/// ThreadSanitizer run of the corpus is to report it.
#[test]
fn reads_a_split_adds_meet_no_write_of_another_layer() {
    let program = build_program(&compile_program_with_overlap("parallel/added_reads.wf"));
    for workers in ["1", "4"] {
        let output = program.run_with_workers(Some(workers));
        assert_eq!(output.status.code(), Some(0), "{workers}: {output:?}");
        assert!(output.stderr.is_empty(), "{workers}: {output:?}");
    }
}

/// [SHARE-3, WAIT-2] a statement that writes a map wakes the guards on it,
/// however it writes. In forms 0 to 3 two contexts take turns by a value they
/// add to below an entry's payload, holding the map whole: the match stands in
/// the block, in a callee, in a callee beside a second map, or borrows the
/// entry. Forms 4 and 5 swap the map with another and clear it. Forms 6 to 16
/// write through a key set, by a callee or in the block; through a generic
/// statement and a function parameter; to an entry or below one of the whole
/// map after a read of another map; before a return, a break, a give and a
/// propagated error leave the block; and through a reference a branch chose. The release trusts the checker's write effects alone, so a form
/// judged a read stops with the runtime's report that every context waits.
#[test]
fn writes_below_an_entry_of_a_map_held_whole_wake_its_guards() {
    let program = build_program(&compile_program("map_whole_wakes.wf"));
    let mut failed = Vec::new();
    for form in 0..17 {
        let arguments = vec![b"form".as_slice(); form];
        for drivers in ["1", "4"] {
            let output = program.run_with_settings_and_arguments(
                None,
                &[("WF_DRIVERS", drivers)],
                &arguments,
            );
            if output.status.code() != Some(0) {
                failed.push(format!(
                    "form {form}, drivers {drivers}: {:?}",
                    output.status
                ));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

/// [SHARE-3] a statement that only reads a map wakes no guard on it: beside
/// eight reads of one entry without a guard, or with one over the whole map,
/// one entry, a key set or two entries, a context waiting for a value is
/// woken once, by the one write. In the last form a statement that would
/// write two maps of the state parks beside it: its
/// false guard wakes nobody, so the write wakes those two alone. A
/// guarded read holds its entry alone, and its release once woke the map's
/// guards as a write does (two wakes). One driver runs the woken context
/// before the write, so an early wake is a wake of its own. The handoff
/// monitor's clock stands still, so the waiter is not asked to yield and
/// registers before the reads: a waiter that registered after them would miss
/// a wake they make, and the counts would be the same.
#[test]
fn reads_of_a_map_wake_no_guard() {
    let clock = "#include <stdint.h>\nuint64_t wf__guard_clock_ns(void) { static uint64_t now = 1; return now += 2000000; }\n\
                 uint64_t wf__monitor_clock_ns(void) { return 1; }\n";
    let program = build_program_with_guard_counters(&compile_program("map_read_wakes.wf"), clock);
    let mut woken = Vec::new();
    for form in 0..6 {
        let arguments = vec![b"form".as_slice(); form];
        let output =
            program.run_with_settings_and_arguments(None, &[("WF_DRIVERS", "1")], &arguments);
        assert_eq!(output.status.code(), Some(0), "form {form}: {output:?}");
        let stderr = String::from_utf8(output.stderr).expect("guard counters are UTF-8");
        let counters = stderr
            .lines()
            .find_map(|line| line.strip_prefix("guard_counters,"))
            .expect("the bridge reports its guard counters");
        woken.push(
            counters
                .split(',')
                .next()
                .expect("the count of woken guards")
                .to_owned(),
        );
    }
    assert_eq!(
        woken,
        ["1", "1", "1", "1", "1", "2"],
        "entry, guarded whole, guarded entry, guarded key set, guarded pair of entries, false guard over two maps"
    );
}

/// [PAR-2, SHARE-2] a loop in a statement that is split, and whose rounds are
/// the first to use the statement's entries or maps, reads them under the
/// statement's locks, as another context's writes of both are never half
/// done.
#[test]
fn a_split_loop_in_a_statement_reads_under_its_locks() {
    let parallel = build_program(&compile_program_with_overlap("split_loop_in_statement.wf"));
    let sequential = build_program(&compile_program_without_overlap(
        "split_loop_in_statement.wf",
    ));
    for (build, program, drivers) in [
        ("parallel", &parallel, "1"),
        ("parallel", &parallel, "2"),
        ("sequential", &sequential, "2"),
    ] {
        let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
        let output = program.run_with_settings(Some("4"), &settings);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{build}, drivers {drivers}: {output:?}"
        );
        assert!(
            output.stderr.is_empty(),
            "{build}, drivers {drivers}: {output:?}"
        );
    }
}

/// The definition of the Whitefoot function `name` in `module`.
fn definition<'module>(module: &'module str, name: &str) -> &'module str {
    let symbol = format!("@wf_{name}(");
    let start = module
        .match_indices("\ndefine ")
        .map(|(at, _)| at + 1)
        .find(|at| {
            module[*at..]
                .lines()
                .next()
                .is_some_and(|line| line.contains(&symbol))
        })
        .unwrap_or_else(|| panic!("the module defines {name}"));
    let length = module[start..].find("\n}").expect("a definition ends");
    &module[start..start + length]
}

/// Runs each form of `program`, by its number of arguments, in a process of
/// its own, so that a report of one form hides no other, with its calls
/// handed out and its loops split, and once built without either. Gives what
/// each form that did not end with status 0 did.
fn failed_forms(program: &str, parallel: &str, forms: usize) -> Vec<String> {
    let parallel = build_program(parallel);
    let sequential = build_program(&compile_program_without_overlap(program));
    let mut failed = Vec::new();
    for form in 0..forms {
        let arguments = vec![b"form".as_slice(); form];
        let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", "2")];
        for (build, program) in [("parallel", &parallel), ("sequential", &sequential)] {
            let output = program.run_with_settings_and_arguments(Some("4"), &settings, &arguments);
            if output.status.code() != Some(0) || !output.stderr.is_empty() {
                let stderr = String::from_utf8_lossy(&output.stderr);
                let report = stderr
                    .lines()
                    .find(|line| line.starts_with("SUMMARY"))
                    .unwrap_or_default();
                failed.push(format!(
                    "form {form}, {build}: {:?} {report}",
                    output.status
                ));
            }
        }
    }
    failed
}

/// [SHARE-3, PAR-2] a loop that is the first to use what its statement names
/// still runs in parts, which take no lock, so the statement takes the locks
/// before it: of one object, of one map in it and of two, for a loop in a loop and
/// for one in a branch. Without a lock a statement reads another's write half
/// done.
#[test]
fn a_statement_locks_what_its_split_loop_is_the_first_to_use() {
    let parallel = compile_program_with_overlap("split_loop_locks.wf");
    let mut unlocked = Vec::new();
    for name in [
        "one_object",
        "one_map",
        "two_maps",
        "nested_loop",
        "in_branch",
    ] {
        let split = format!("@wf__par_split_{name}");
        let (before, _) = definition(&parallel, name)
            .split_once(&split)
            .unwrap_or_else(|| panic!("{name}'s loop is split"));
        let locks = [
            "@wf__shared_acquire(",
            "@wf__shared_take(",
            "@wf__table_hold_take(",
            "@wf__atomic_group_acquire(",
            "@wf__atomic_group_take(",
        ];
        if !locks.iter().any(|lock| before.contains(lock)) {
            unlocked.push(name);
        }
    }
    let failed = failed_forms("split_loop_locks.wf", &parallel, 5);
    assert!(
        unlocked.is_empty() && failed.is_empty(),
        "no lock before the split loop: {unlocked:?}\n{}",
        failed.join("\n")
    );
}

/// [PAR-1, SHARE-2] in a statement that holds a map whole, a call that reads
/// all of it runs beside one that reads an entry or a key set's entries it is
/// handed, since selecting those writes nothing. A named reference that may
/// be written selects its entry to write, so the call before it ends first,
/// also where the reference is only read. A call after it runs beside one
/// that reads through it.
#[test]
fn a_whole_map_read_runs_beside_no_selection_that_writes() {
    let parallel = compile_program_with_overlap("read_beside_selection.wf");
    let failed = failed_forms("read_beside_selection.wf", &parallel, 6);
    let handed_out = [
        "beside_count",
        "beside_scan",
        "beside_key_set",
        "around_written",
        "around_read",
        "before_named",
    ]
    .map(|name| {
        (
            name,
            definition(&parallel, name)
                .matches("@wf__par_acquire_lane(")
                .count(),
        )
    });
    assert!(
        failed.is_empty(),
        "handed out: {handed_out:?}\n{}",
        failed.join("\n")
    );
    assert_eq!(
        handed_out,
        [
            ("beside_count", 1),
            ("beside_scan", 1),
            ("beside_key_set", 1),
            ("around_written", 0),
            ("around_read", 1),
            ("before_named", 0),
        ]
    );
}

/// The functions `names` of the module `parallel`, each with whether it hands
/// a loop of its own out in parts.
fn split_loops<const N: usize>(
    parallel: &str,
    names: [&'static str; N],
) -> [(&'static str, bool); N] {
    names.map(|name| (name, definition(parallel, name).contains("@wf__par_split_")))
}

/// [PAR-2, SHARE-2] a loop that selects a held map's entries by a key set in
/// every round and only reads them runs in parts, also in a function that
/// writes the map after the loop: the parts select without a write.
#[test]
fn a_loop_that_reads_a_held_maps_entries_by_a_key_set_is_split() {
    let parallel = compile_program_with_overlap("key_set_loops.wf");
    let failed = failed_forms("key_set_loops.wf", &parallel, 2);
    let split = split_loops(&parallel, ["total", "total_and_clear"]);
    assert!(failed.is_empty(), "split: {split:?}\n{}", failed.join("\n"));
    assert_eq!(split, [("total", true), ("total_and_clear", true)]);
}

/// [PAR-2, SHARE-2] a loop that selects entries in every round and writes the
/// map runs in place, since each selection to write notes its keys in the
/// statement's one record, also where it writes only entries selected before
/// the loop.
#[test]
fn a_loop_that_selects_a_held_maps_entries_to_write_runs_in_place() {
    let parallel = compile_program_with_overlap("key_set_writes.wf");
    let failed = failed_forms("key_set_writes.wf", &parallel, 2);
    let split = split_loops(&parallel, ["fill", "fill_beside"]);
    assert!(failed.is_empty(), "split: {split:?}\n{}", failed.join("\n"));
    assert_eq!(split, [("fill", false), ("fill_beside", false)]);
}

/// [PAR-2, SHARE-2] a loop that selects a held map's entries by a key set of
/// its round's own element of a window is split, also where each round writes
/// its own, and runs in place where all select by the first.
#[test]
fn loops_over_a_window_of_key_sets_give_the_sequential_result() {
    let parallel = compile_program_with_overlap("key_set_window_loops.wf");
    let failed = failed_forms("key_set_window_loops.wf", &parallel, 3);
    let split = split_loops(&parallel, ["own_set", "last_set", "read_own_set"]);
    assert!(failed.is_empty(), "split: {split:?}\n{}", failed.join("\n"));
    assert_eq!(
        split,
        [
            ("own_set", true),
            ("last_set", false),
            ("read_own_set", true)
        ]
    );
}

/// Whether the function `name` of `module` takes a lock before its split
/// loop.
fn locks_before_split(module: &str, name: &str) -> bool {
    let (before, _) = definition(module, name)
        .split_once("@wf__par_split_")
        .unwrap_or_else(|| panic!("{name}'s loop is split"));
    [
        "shared_acquire(",
        "shared_take(",
        "table_hold_take(",
        "atomic_group_acquire(",
        "atomic_group_take(",
    ]
    .iter()
    .any(|lock| before.contains(&format!("@wf__{lock}")))
}

/// [SHARE-3, PAR-2] the lock comes before the split loop also where the loop
/// writes the object, where an exit may leave the statement before it, and
/// where the guard reads another part of the state. A key set's entries are
/// held from the reference to them, which comes before the loop.
#[test]
fn a_statement_holds_what_a_writing_or_guarded_split_loop_first_uses() {
    let parallel = compile_program_with_overlap("split_loop_first_uses.wf");
    let failed = failed_forms("split_loop_first_uses.wf", &parallel, 5);
    let locked =
        ["write_cells", "after_exit"].map(|name| (name, locks_before_split(&parallel, name)));
    let split = split_loops(
        &parallel,
        ["guarded_gate", "guarded_entry", "key_set_entries"],
    );
    assert!(
        failed.is_empty(),
        "locked: {locked:?}, split: {split:?}\n{}",
        failed.join("\n")
    );
    assert_eq!(locked, [("write_cells", true), ("after_exit", true)]);
    assert_eq!(
        split,
        [
            ("guarded_gate", true),
            ("guarded_entry", true),
            ("key_set_entries", true)
        ]
    );
}

/// [SHARE-2, SHARE-3, PAR-2] loops over entries: of two maps in a loop in
/// a branch, used again after it; selected by a key set in a loop in a loop;
/// and selected in each round beside entries the loop writes, of the other
/// map, or of the same one, which is not split.
#[test]
fn split_loops_over_entries_give_the_sequential_result() {
    let parallel = compile_program_with_overlap("split_loop_entries.wf");
    let failed = failed_forms("split_loop_entries.wf", &parallel, 4);
    let split = split_loops(
        &parallel,
        [
            "entries_in_branch",
            "total_nested",
            "fill_beside_other",
            "fill_beside_same",
        ],
    );
    assert!(failed.is_empty(), "split: {split:?}\n{}", failed.join("\n"));
    assert_eq!(
        split,
        [
            ("entries_in_branch", true),
            ("total_nested", true),
            ("fill_beside_other", true),
            ("fill_beside_same", false),
        ]
    );
}

/// [PAR-1, SHARE-2] a count of a held map runs beside no selection that
/// writes, also in the block of a guarded statement, and still
/// runs beside two calls that each read a selection. A selection for a
/// reading call takes no write from one named before it by the same key set,
/// and a branch on a call or a function parameter changes no result.
#[test]
fn a_selection_writes_only_where_no_reader_of_the_map_runs() {
    let parallel = compile_program_with_overlap("selection_corners.wf");
    let failed = failed_forms("selection_corners.wf", &parallel, 6);
    let selections = ["beside_named", "beside_two"].map(|name| {
        let body = definition(&parallel, name);
        let writes = body
            .lines()
            .filter_map(|line| {
                let reads = line.contains("@wf__table_held_entry(");
                (reads || line.contains("@wf__map_own_entry(")).then_some(!reads)
            })
            .collect::<Vec<_>>();
        (name, body.matches("@wf__par_acquire_lane(").count(), writes)
    });
    let split = split_loops(&parallel, ["looked_up_in_rounds"]);
    assert!(
        failed.is_empty(),
        "handed out: {selections:?}, split: {split:?}\n{}",
        failed.join("\n")
    );
    assert_eq!(
        selections,
        [
            ("beside_named", 0, vec![true, true]),
            ("beside_two", 2, vec![false, false, true])
        ]
    );
    assert_eq!(split, [("looked_up_in_rounds", true)]);
}

/// Another context closes one object and then a second, and in order the
/// second object's handle in `name` ends first, so the context never receives
/// the first object's state alone, status 1. The members that end the two
/// handles touch nothing else in common, so the ledger denies them for the
/// handle, and running them overlapped would give that status. Status 0 says
/// that both handles ended after the context closed its own, and 3, which a
/// loaded machine can give, that both ended before.
///
/// `statement` is the text that begins the one line where those members
/// stand, and `rule` the one that judges them: the program holds other members
/// refused for a handle.
fn handles_end_in_order(name: &str, statement: &str, rule: &str) {
    let source = String::from_utf8(read_program(name)).expect("the program is text");
    let lines = (1..)
        .zip(source.lines())
        .filter(|(_, text)| text.trim_start().starts_with(statement))
        .map(|(line, _)| line)
        .collect::<Vec<u32>>();
    let [line] = lines[..] else {
        panic!("{statement} begins {lines:?}");
    };
    let ledger = program_permission_ledger(name);
    assert!(
        ledger.iter().any(|entry| {
            entry.starts_with(&format!("{rule} "))
                && entry.split(".wf:").nth(1).is_some_and(|rest| rest.starts_with(&format!("{line})")))
                && entry.contains("not granted: a member writes or consumes an outside place that holds a shared handle")
        }),
        "{rule} at line {line}: {ledger:#?}"
    );
    let program = build_program(&compile_program_with_overlap(name));
    let output = program.run_with_settings(Some("4"), &[("WF_DRIVERS", "2")]);
    assert!(matches!(output.status.code(), Some(0 | 3)), "{output:?}");
}

/// [PAR-1, SHARE-1]
#[test]
fn statements_that_end_shared_handles_end_them_in_order() {
    handles_end_in_order(
        "parallel/handle_ends_in_two_calls.wf",
        "let long = end_after(",
        "PAR-1",
    );
}

/// [PAR-2, SHARE-1]
#[test]
fn iterations_that_end_shared_handles_end_them_in_order() {
    handles_end_in_order(
        "parallel/handle_ends_in_iterations.wf",
        "for (i in 0_u64..1024_u64) {",
        "PAR-2",
    );
}
