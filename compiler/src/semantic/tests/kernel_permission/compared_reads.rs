//! [PAR-1, DER-1] two writes under a fact about a value below a row of joined
//! references. The value may be at `2^levels` places, and each two of its
//! reads may be at one: the search asks which reads have such another.

use std::fmt::Write as _;

use crate::semantic::kernel;
use crate::semantic::kernel::derive::literal::Lin;
use crate::semantic::kernel::derive::search::{Problem, set_read_trace, take_pairs_compared};
use crate::semantic::kernel::derive::theory::AtomKind;
use crate::semantic::kernel::tallies::{Counting, Tally};

use super::{concrete, report};

fn below_joined_references(levels: usize) -> String {
    let mut out = "struct L0 {\n  n: u64;\n}\n\n".to_owned();
    for level in 1..=levels {
        let _ = write!(out, "struct L{level} {{\n  items: Array<L{}, 4>;\n}}\n\n", level - 1);
    }
    let _ = write!(
        out,
        "fn probe(root: &L{levels}, cells: &[u64], n: u64, x: u64, y: u64, x1: u64, z: u64) -> result: unit reads(root), writes(cells) contract {{\n  requires x < 4_u64;\n  requires y < 4_u64;\n  requires cells^.len == 8_u64;\n  requires x1 < 8_u64;\n  requires z < 8_u64;\n}} {{\n  let q{levels} = root;\n"
    );
    for level in (0..levels).rev() {
        let above = level + 1;
        let _ = write!(out, "  let q{level} = &q{above}^.items[x];\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.items[y];\n  }}\n");
    }
    out.push_str("  if q0^.n < 5_u64 {\n    set cells^[x1] = 1_u64;\n    set cells^[z] = 2_u64;\n  }\n  return unit;\n}\n");
    out
}

/// The reads grow four-fold from 6 levels to 8 and their pairs sixteen-fold;
/// the pairs compared grow with the reads.
#[test]
fn the_reads_compared_for_a_pair_of_statements_grow_with_the_reads_and_not_their_pairs() {
    let trace = std::env::var_os("WF_TRACE_COMPARED_READS").is_some();
    set_read_trace(trace);
    let [few, many] = [6, 8].map(|levels| {
        take_pairs_compared();
        if trace {
            eprintln!("read-trace fixture {levels}");
        }
        let counting = Counting::start();
        let functions = concrete(&below_joined_references(levels));
        let compared = take_pairs_compared();
        let all = counting.of(Tally::ReadPair);
        eprintln!("read-tally {levels} caller={compared} workers={} total={all}", all - compared as u64);
        let reported = report(&functions, "probe");
        if trace {
            eprintln!("read-report {levels} {reported:?}");
        }
        assert!(reported.contains("cells"), "the writes are judged");
        compared
    });
    set_read_trace(false);
    eprintln!("{few} pairs compared at 6 levels, {many} at 8");
    assert!(few > 0 && many <= 5 * few, "{few} pairs compared at 6 levels, {many} at 8");
}

#[test]
fn the_comparison_count_includes_a_worker() {
    let compare = || {
        let mut problem = Problem { atoms: vec![AtomKind::Plain; 2], ..Problem::default() };
        problem.atoms.extend([0, 1].map(|atom| AtomKind::Read { base: 0, subscripts: vec![Lin::atom(atom)] }));
        assert!(!problem.contradictory().0);
    };
    take_pairs_compared();
    compare();
    let caller = take_pairs_compared();
    assert!(caller > 0, "the two reads are compared");
    let counting = Counting::start();
    let recordings = kernel::recordings();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            kernel::join(recordings);
            compare();
        });
    });
    let worker = take_pairs_compared();
    eprintln!("worker comparison count: caller={caller}, old={worker}, shared={}", counting.of(Tally::ReadPair));
    assert_eq!(worker, caller, "counting follows the proof onto a worker");
}
