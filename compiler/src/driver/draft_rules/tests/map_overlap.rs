//! [PAR-1, SHARE-1] a map that is a value gives no permission to run two
//! writes of it at the same time: the runtime's write path for a map no
//! other context reaches takes no lock.

use super::super::compile_with_overlap_under;
use crate::{CompilerLimits, OverlapLowering, RuleSet, SourceInput};

const SOURCE: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

struct Pair {
  left: ConcurrentHashMap<u64>;
  right: ConcurrentHashMap<u64>;
}

fn put(map: &ConcurrentHashMap<u64>, key: &[u8]) -> result: unit reads(key), writes(map) {
  set map^[key] = Some<u64>(value: 1_u64);
  return unit;
}

fn fill(slot: &Option<u64>) -> result: unit writes(slot) {
  set slot^ = Some<u64>(value: 1_u64);
  return unit;
}

fn run(pair: &Pair) -> result: unit writes(pair) {
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
CALLS  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = map_new::<u64>(capacity: 1_u64);
  let right = map_new::<u64>(capacity: 1_u64);
  let pair = Pair(left: move left, right: move right);
  run(pair: &pair);
  return std::process::exit_status(code: 0_u8);
}
";

/// Whether the parallel lowering of `run`, whose body is `calls`, offers one
/// of them to another worker. `main` may offer a call of its own.
fn overlaps(calls: &str) -> bool {
    let source = SOURCE.replace("CALLS", calls);
    let inputs = [SourceInput::new("draft.wf", source.as_bytes())];
    let module = compile_with_overlap_under(
        &inputs,
        CompilerLimits::default(),
        OverlapLowering::On,
        RuleSet::Draft,
    )
    .unwrap_or_else(|failure| panic!("the draft's rules compile the program: {failure}"))
    .into_string();
    let offering = module
        .split("\ndefine ")
        .filter(|definition| definition.contains("call ptr @wf__par_acquire_lane("))
        .filter_map(|definition| definition.split_once('@')?.1.split_once('('))
        .map(|(name, _)| name)
        .collect::<Vec<_>>();
    println!("{calls}offered in {offering:?}");
    offering.iter().any(|name| name.starts_with("wf_run"))
}

#[test]
fn writes_of_one_map_never_run_at_the_same_time() {
    assert!(
        overlaps("  put(map: &pair^.left, key: a);\n  put(map: &pair^.right, key: b);\n"),
        "writes of two maps may"
    );
    assert!(
        !overlaps("  put(map: &pair^.left, key: a);\n  put(map: &pair^.left, key: b);\n"),
        "two calls that write one map"
    );
    assert!(
        !overlaps("  fill(slot: &pair^.left[a]);\n  fill(slot: &pair^.left[b]);\n"),
        "two calls that write entries of one map"
    );
}
