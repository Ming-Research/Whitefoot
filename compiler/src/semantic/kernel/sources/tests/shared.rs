//! A chain of subscripts, each offset the sum of two elements selected at the
//! offset before it, walked against a state, at a call, by a lift and in a
//! range clause. Written out as a tree the last read doubles with every link,
//! so the chain is short enough that walking it as one ends and fails the
//! count. A clause cannot write this chain while the
//! active checker judges beside the new one, since that checker reads no
//! element's subscript as another subscript's offset, so the reads are built
//! here as formation builds them.

use std::sync::Arc;

use super::super::super::derive::{self, Shortcuts};
use super::super::super::invariant::limit::carried;
use super::super::super::invariant::{Subject, lift};
use super::super::contracts::{Binder, read_reads};
use super::*;
use crate::semantic::kernel::relation::{
    DomainSide, Formed, RangeClause, Read, Relation, Root, Shared, Step as ReadStep, Sum, Version,
    compare,
};
use crate::semantic::kernel::state::facts::{ClauseName, Fact};
use crate::semantic::kernel::tallies::{Counting, Tally};

const LINKS: usize = 10;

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
fn chain_of(links: usize) -> Read {
    let mut offset = Shared::new(Linear::constant(0));
    for _ in 0..links {
        offset = Shared::new(Linear {
            terms: vec![
                (element(0, &offset), Num::ONE),
                (element(1, &offset), Num::ONE),
            ],
            constant: Num::ZERO,
        });
    }
    element(0, &offset)
}

fn chain() -> Read {
    chain_of(LINKS)
}

/// Whether `counted` is some work, at most `each` for every link.
fn linear(counted: u64, each: u64) -> bool {
    counted > 0 && counted <= each * LINKS as u64
}

const PROBE: &str = "fn need(v: &Array<u64, 4>, w: &Array<u64, 4>) -> r: unit pure {
  return unit;
}

fn probe(v: &Array<u64, 4>, w: &Array<u64, 4>) -> r: u64 reads(v), reads(w) {
  need(v: v, w: w);
  let x = v^[0_u64];
  let y = w^[0_u64];
  let z = x +wrap y;
  return z;
}
";

#[test]
fn a_chain_of_subscripts_is_compared_listed_and_evaluated_once_per_link() {
    with_sources_of(
        PROBE,
        "probe",
        &mut Scripted::all(Outcome::Proved),
        |kept, state, _| {
            let at = return_point(&kept.form);
            let (read, other) = (chain(), chain());

            let counting = Counting::start();
            assert!(read == other && read.cmp(&other).is_eq());
            let mut reads = Vec::new();
            read_reads(&read, &mut reads);
            let value = state.value_of(at, &read).expect("the chain reads");
            let counted =
                [Tally::Comparison, Tally::Walk, Tally::Term].map(|tally| counting.of(tally));
            assert!(
                counted.iter().all(|&counted| linear(counted, 4)),
                "comparisons, terms listed and terms evaluated: {counted:?}"
            );
            assert!(value.is_some());
            assert_eq!(value, state.value_of(at, &other).expect("the chain reads"));
        },
    );
}

/// [REL-3] a contract's read at a call reads the argument's referent.
#[test]
fn a_chain_of_subscripts_is_evaluated_at_a_call_once_per_link() {
    with_sources_of(
        PROBE,
        "probe",
        &mut Scripted::all(Outcome::Proved),
        |kept, state, _| {
            let (block, index, call) = kept
                .form
                .blocks
                .iter()
                .enumerate()
                .find_map(|(block, held)| {
                    held.instructions
                        .iter()
                        .enumerate()
                        .find_map(|(index, instruction)| match instruction {
                            IrInstruction::Analysis(IrAnalysisInstruction::Call {
                                call, ..
                            }) => Some((block, index, call)),
                            _ => None,
                        })
                })
                .expect("the call");
            let binder = Binder::Call {
                call,
                before: point(block, index),
                after: point(block, index + 1),
                results: None,
            };

            let counting = Counting::start();
            let value = binder.resolve(state, &chain()).expect("the chain reads");
            let terms = counting.of(Tally::Term);
            assert!(
                value.is_some() && linear(terms, 4),
                "{terms} terms, {value:?}"
            );
        },
    );
}

/// [INV-2] lifting a part's invariant rewrites each read of it.
#[test]
fn a_chain_of_subscripts_is_lifted_once_per_link() {
    let items = "struct Small {
  n: u64;
  invariant small(e): e.n < 4_u64;
}

fn hold(x: &Small) -> r: unit pure {
  return unit;
}
";
    let forms = forms_of(items, &["hold"]);
    let form = kept(&forms, "hold");
    let mut found = carried(
        form.function.parameters[0].ty,
        form.types(),
        &form.contracts,
    );
    let mut invariant = found.pop().expect("one invariant");
    invariant.invariant.formed = Ok(Formed::Plain(compare(
        &Sum::term(chain()),
        Written::Less,
        &Sum::constant(Num::from(4)),
    )));
    let subject = Subject {
        root: Root::Parameter(0),
        version: Version::Entry,
        referent: true,
    };

    let counting = Counting::start();
    lift(&invariant, &subject).expect("the invariant is lifted");
    let walked = counting.of(Tally::Walk);
    assert!(linear(walked, 4), "{walked} terms");
}

/// The chain guards a range clause, is its conclusion and is read on the path
/// to it. Twice the links are at most two and a half times the work, which a
/// walk of the chain for every literal over it is not.
#[test]
fn a_range_clause_over_a_chain_of_subscripts_is_formed_once_per_link() {
    with_sources_of(
        PROBE,
        "probe",
        &mut Scripted::all(Outcome::Proved),
        |kept, state, _| {
            let at = return_point(&kept.form);
            let mut counted_over = |links| {
                let bounded = || {
                    compare(
                        &Sum::term(chain_of(links)),
                        Written::LessEqual,
                        &Sum::constant(Num::from(5)),
                    )
                };
                let clause = RangeClause {
                    binders: Vec::new(),
                    endpoints: Vec::new(),
                    path_reads: vec![chain_of(links)],
                    guards: vec![bounded()],
                    conclusions: vec![bounded()],
                    written: Arc::default(),
                    guard_reads: Vec::new(),
                    conclusion_reads: vec![Vec::new()],
                };
                let fact = Fact::Clause {
                    name: ClauseName::Unnamed,
                    clause,
                    at,
                    roots: Vec::new(),
                };
                let counting = Counting::start();
                derive::judge_with(state, at, &[fact], &Relation::False, Shortcuts::On)
                    .expect("the clause forms");
                [Tally::Term, Tally::Walk].map(|tally| counting.of(tally))
            };

            let short = counted_over(LINKS);
            assert!(
                short.iter().all(|&counted| linear(counted, 100)),
                "terms formed and terms walked: {short:?}"
            );
            let long = counted_over(2 * LINKS);
            assert!(
                short
                    .iter()
                    .zip(&long)
                    .all(|(&short, &long)| 2 * long <= 5 * short),
                "terms formed and terms walked: {short:?} at {LINKS} links, {long:?} at twice as many"
            );
        },
    );
}
