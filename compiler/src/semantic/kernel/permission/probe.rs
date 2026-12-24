//! Temporary (#1945): how the permissions change in a state with the fact
//! sources, and which granted pairs have a second member with obligations.

use std::collections::BTreeSet;

use super::super::sources::obligations::{self, RecordKind};
use super::super::state::StateFailure;
use super::super::state::loops::Iterations;
use super::accumulate::{Summaries, accumulating};
use super::judge::{Decide, Members, iteration_roots, mets, pairs, statements};
use super::members::Tree;
use super::{Apart, Body, Permissions, Program, Verdict, alone};

pub(super) fn asked() -> Option<String> {
    std::env::var("W1945_PROBE").ok()
}

fn kind(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Granted => "granted".to_owned(),
        Verdict::NotGranted(found) => format!("{:?}", found.disposition),
        Verdict::Excluded(found) => format!("{found:?}"),
        Verdict::Rests(_) => "rests".to_owned(),
    }
}

pub(super) fn probe(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    permissions: &Permissions,
    summaries: &mut Summaries<'_, '_>,
) -> Result<(), StateFailure> {
    let (Some(asked), Some(read)) = (asked(), &body.sourced) else {
        return Ok(());
    };
    let function = &body.function;
    let name = &function.name;
    let mut ordinary = alone::iteration(program, body, read, &[], &[])?;
    if asked == "cases" {
        for (number, why) in &ordinary.sources.unanswered {
            let record = &function.obligations[*number as usize];
            eprintln!(
                "PROBE UNANSWERED\t{name}\t{why:?}\t{:?}\t{:?}",
                obligations::kind(function, record),
                record.site.components()
            );
        }
        for (point, why) in &ordinary.sources.unjudged {
            eprintln!("PROBE UNJUDGED\t{name}\t{why:?}\t{point:?}");
        }
        eprintln!("PROBE UNFORMED\t{name}\t{:?}", ordinary.unformed);
    }
    let headed = function.range_facts.loops.values().any(|range| !range.invariants.is_empty())
        || function
            .obligations
            .iter()
            .any(|record| obligations::kind(function, record) == RecordKind::HeaderInvariant);
    for (region, id) in tree.counted_loops() {
        let node = tree.node(region);
        let Some(judged) = permissions.loops.iter().find(|judged| Some(&judged.node) == node.as_ref()) else {
            continue;
        };
        if judged.apart == Some(Apart::Holds) {
            continue;
        }
        let points = tree.iteration(region);
        if tree.exclusion(program, function, &points, tree.body(region), Some(id)).is_some() {
            continue;
        }
        let mut own;
        let state = if headed {
            own = alone::iteration(program, body, read, &[region], &[])?;
            &mut own.state
        } else {
            &mut ordinary.state
        };
        let Iterations::Counted(counted) = state.counted_loop(region)? else {
            continue;
        };
        let member = mets(state, &points)?;
        let roots = iteration_roots(state, &points);
        let tags = accumulating(state, &[(points.as_slice(), member.as_slice())], Some(&mut *summaries))?;
        let verdict = pairs(
            state,
            tree,
            counted.entry,
            Members::Iterations(&counted),
            &roots,
            (&member, &member),
            (&tags, Decide::Standard),
        )?
        .verdict;
        let (old, new) = (kind(&judged.verdict), kind(&verdict));
        if old != new && !(old == "rests" && new == "granted") {
            eprintln!("PROBE LOOP\t{name}\t{:?}\t{old}\t{new}", judged.node.components());
        }
    }
    let (mut granted, mut owing, mut informed, mut walked) = (0_usize, 0_usize, 0_usize, 0_usize);
    let mut walks = BTreeSet::new();
    for ((first, second), judged) in tree.adjacent().into_iter().zip(&permissions.pairs) {
        if matches!(judged.verdict, Verdict::Excluded(_)) {
            continue;
        }
        let new = statements(program, body, tree, &mut ordinary.state, (first, second), summaries)?;
        let (old, new) = (kind(&judged.verdict), kind(&new));
        if old != new {
            eprintln!("PROBE PAIR\t{name}\t{:?}\t{old}\t{new}", judged.second.components());
        }
        if new != "granted" {
            continue;
        }
        granted += 1;
        let site = &judged.second;
        let owes = function
            .obligations
            .iter()
            .any(|record| record.site.components().starts_with(site.components()));
        if !owes {
            continue;
        }
        owing += 1;
        let (Some(one), Some(two)) = (tree.statement(first).first().copied(), tree.statement(second).first().copied())
        else {
            continue;
        };
        if ordinary.state.facts(one)? == ordinary.state.facts(two)? {
            continue;
        }
        informed += 1;
        let points = tree.statement(second);
        walked += points.len();
        walks.extend(points.iter().map(|point| (point.block.0, point.index)));
    }
    let points = body.form.blocks.iter().map(|block| block.instructions.len()).sum::<usize>();
    eprintln!(
        "PROBE STAT\t{name}\t{points}\t{granted}\t{owing}\t{informed}\t{walked}\t{}",
        walks.len()
    );
    Ok(())
}
