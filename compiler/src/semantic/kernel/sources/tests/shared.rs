//! A chain of subscripts, each offset the sum of two elements selected at the
//! offset before it, walked against a state. Written out as a tree the last
//! read doubles with every link. A clause cannot write this chain while the
//! active checker judges beside the new one, since that checker reads no
//! element's subscript as another subscript's offset, so the reads are built
//! here as formation builds them.

use std::sync::Arc;

use super::super::super::derive::{self, Shortcuts};
use super::super::contracts::read_reads;
use super::*;
use crate::semantic::kernel::relation::{DomainSide, RangeClause, Read, Relation, Root, Shared, Step as ReadStep, Version};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::tallies::{Counting, Tally};

const LINKS: usize = 40;

/// Element `offset` of the parameter at `position`.
fn element(position: u32, offset: &Shared<Linear<Read>>) -> Read {
    Read {
        root: Root::Parameter(position),
        steps: vec![ReadStep::Referent, ReadStep::Index(offset.clone())],
        version: Version::AtPoint,
        domain: DomainSide::ProvedBefore,
    }
}

/// `v^[d] + w^[d]`, `d` being the sum before it, `links` times, and the read
/// of `v` at the last.
fn chain(links: usize) -> Read {
    let mut offset = Shared::new(Linear::constant(0));
    for _ in 0..links {
        offset = Shared::new(Linear {
            terms: vec![(element(0, &offset), Num::ONE), (element(1, &offset), Num::ONE)],
            constant: Num::ZERO,
        });
    }
    element(0, &offset)
}

#[test]
fn a_chain_of_subscripts_is_compared_listed_and_evaluated_once_per_link() {
    let items = "fn probe(v: &Array<u64, 4>, w: &Array<u64, 4>) -> r: u64 reads(v), reads(w) {
  let x = v^[0_u64];
  let y = w^[0_u64];
  let z = x +wrap y;
  return z;
}
";
    with_sources_of(items, "probe", &mut Scripted::all(Outcome::Proved), |kept, state, _| {
        let at = return_point(&kept.form);
        let (read, other) = (chain(LINKS), chain(LINKS));
        let linear = |counted: u64| counted > 0 && counted <= 4 * LINKS as u64;

        let counting = Counting::start();
        assert!(read == other && read.cmp(&other).is_eq());
        let compared = counting.of(Tally::Comparison);
        assert!(linear(compared), "{compared} comparisons");

        let mut reads = Vec::new();
        read_reads(&read, &mut reads);
        assert!(reads.len() <= 4 * LINKS, "{} reads", reads.len());

        let value = state.value_of(at, &read).expect("the chain reads");
        let terms = counting.of(Tally::Term);
        assert!(value.is_some() && linear(terms), "{terms} terms, {value:?}");
        assert_eq!(value, state.value_of(at, &other).expect("the chain reads"));
    });
}

/// A range clause over the chain names it once per link too. The chain is
/// short enough that forming it as a tree ends and fails the count.
#[test]
fn a_range_clause_over_a_chain_of_subscripts_is_formed_once_per_link() {
    const SHORT: usize = 10;
    let items = "fn probe(v: &Array<u64, 4>, w: &Array<u64, 4>) -> r: u64 reads(v), reads(w) {
  let x = v^[0_u64];
  let y = w^[0_u64];
  let z = x +wrap y;
  return z;
}
";
    with_sources_of(items, "probe", &mut Scripted::all(Outcome::Proved), |kept, state, _| {
        let at = return_point(&kept.form);
        let clause = RangeClause {
            binders: Vec::new(),
            endpoints: Vec::new(),
            path_reads: vec![chain(SHORT)],
            guards: Vec::new(),
            conclusions: Vec::new(),
            written: Arc::default(),
            guard_reads: Vec::new(),
            conclusion_reads: Vec::new(),
        };
        let fact = Fact::Clause { lexical: None, clause, at, roots: Vec::new() };

        let counting = Counting::start();
        derive::judge_with(state, at, &[fact], &Relation::False, Shortcuts::On).expect("the clause forms");
        let terms = counting.of(Tally::Term);
        assert!(terms > 0 && terms <= 20 * SHORT as u64, "{terms} terms");
    });
}
