//! The row a rejection of [EFF-2] suggests, and what of a body the declared
//! row lacks, read from the graph of the body's paths.
//!
//! The paths of an access double at each join of a descent. A suggestion
//! names each of them while the paths that no entry of a single access covers
//! are at most [`LISTED`]. Past that, each access of several paths that some
//! entry leaves uncovered is named by the longest common beginning of its
//! paths, which covers all of them and which the access exhibits.

use std::collections::BTreeSet;

use super::super::model::{CheckedEffectStep, CheckedStatePath};
use super::super::place_graph::PlaceId;
use super::super::places::Listing;
use super::super::places::sets::counted;
use super::Checker;
use super::effect_set::{
    Beside, EffectGraph, EffectNodes, EffectRow, EffectSet, EntryTree, PageBesideFilled,
};
use crate::DeclarationId;

/// The most paths of accesses to one of several places that a suggested row
/// names one by one.
const LISTED: usize = 64;

/// The row suggested for a body.
#[derive(Clone, Debug)]
pub(super) struct Suggestion {
    pub(super) row: EffectRow,
    /// The accesses have more paths than a row names one by one, so entries
    /// stand for several of them.
    pub(super) folded: bool,
}

/// How a path stands beside some entries, one answer for each group.
type Standing = [Beside; 3];

impl EffectGraph {
    /// The row to declare for `exhibited`. A row that names several paths by
    /// one entry keeps the entries of `declared` that the body exhibits.
    pub(super) fn suggestion(
        &self,
        exhibited: &EffectSet,
        declared: Option<&EffectRow>,
    ) -> Suggestion {
        self.suggestion_within(exhibited, declared, LISTED)
    }

    fn suggestion_within(
        &self,
        exhibited: &EffectSet,
        declared: Option<&EffectRow>,
        most: usize,
    ) -> Suggestion {
        let (alone, several) = self.apart(exhibited);
        if let Some(listed) = self.uncovered(&alone, &several, most) {
            return Suggestion {
                row: Checker::suggested_effect_row(&alone.union(listed)),
                folded: false,
            };
        }
        let mut row = declared.map_or(EffectRow::PURE, |declared| {
            self.exhibited_entries(declared, exhibited)
        });
        row = row.union(alone);
        for (root, node) in self.deepest_first(&several.writes) {
            if self.remaining(root, node, row.writes.iter()).is_some() {
                row.add_write(self.common(root, node));
            }
        }
        for (root, node) in self.deepest_first(&several.reads) {
            if self
                .remaining(root, node, row.reads.iter().chain(&row.writes))
                .is_some()
            {
                row.add_read(self.common(root, node));
            }
        }
        counted::add(Listing::Rejection, row.reads.len() + row.writes.len());
        Suggestion {
            row: Checker::suggested_effect_row(&row),
            folded: true,
        }
    }

    /// `exhibited` with each access of several paths named by their longest
    /// common beginning.
    pub(super) fn folded(&self, exhibited: &EffectSet) -> EffectSet {
        let fold = |nodes: &EffectNodes| {
            nodes
                .iter()
                .map(|(root, node)| {
                    if self.graph().single(*node) {
                        return (*root, *node);
                    }
                    let common = self.common(*root, *node);
                    (*root, self.graph().path(*root, &common.steps))
                })
                .collect::<EffectNodes>()
        };
        EffectSet {
            reads: fold(&exhibited.reads),
            writes: fold(&exhibited.writes),
            ..exhibited.clone()
        }
    }

    /// The longest common beginning of the paths of `node`.
    pub(super) fn common(&self, root: DeclarationId, node: PlaceId) -> CheckedStatePath {
        let one = |steps: &[CheckedEffectStep]| match steps {
            [step] => Some(*step),
            _ => None,
        };
        CheckedStatePath {
            root,
            steps: self.graph().descend(node, &one),
        }
    }

    /// The first path of `node` in the order a row's entries have.
    fn least(&self, root: DeclarationId, node: PlaceId) -> CheckedStatePath {
        CheckedStatePath {
            root,
            steps: self
                .graph()
                .descend(node, &|steps| steps.iter().min().copied()),
        }
    }

    /// The accesses of one path, listed, and those of several.
    fn apart(&self, exhibited: &EffectSet) -> (EffectRow, EffectSet) {
        let split = |nodes: &EffectNodes| {
            let graph = self.graph();
            nodes
                .iter()
                .copied()
                .partition::<EffectNodes, _>(|(_, node)| graph.single(*node))
        };
        let (reads, several_reads) = split(&exhibited.reads);
        let (writes, several_writes) = split(&exhibited.writes);
        let alone = EffectRow {
            reads: self.list(&reads, Listing::Rejection),
            writes: self.list(&writes, Listing::Rejection),
            allocates: exhibited.allocates,
        };
        let several = EffectSet {
            reads: several_reads,
            writes: several_writes,
            ..EffectSet::NONE
        };
        (alone, several)
    }

    /// The paths of `several` that no entry of `alone` covers; `None` where
    /// they are more than `most`, a path both read and written being one.
    fn uncovered(&self, alone: &EffectRow, several: &EffectSet, most: usize) -> Option<EffectRow> {
        let mut found = [BTreeSet::new(), BTreeSet::new()];
        for (write, nodes) in [(false, &several.reads), (true, &several.writes)] {
            for (root, node) in nodes {
                let reads: &[CheckedStatePath] = if write { &[] } else { &alone.reads };
                let Some(left) = self.remaining(*root, *node, alone.writes.iter().chain(reads))
                else {
                    continue;
                };
                let paths = self.graph().distinct(left, most)?;
                counted::add(Listing::Rejection, paths.len());
                found[usize::from(write)].extend(
                    paths
                        .into_iter()
                        .map(|(root, steps)| CheckedStatePath { root, steps }),
                );
                if found[0].union(&found[1]).count() > most {
                    return None;
                }
            }
        }
        let [reads, writes] = found.map(|paths| paths.into_iter().collect());
        Some(EffectRow {
            reads,
            writes,
            allocates: false,
        })
    }

    /// The paths of `node` that none of `entries` covers.
    fn remaining<'e>(
        &self,
        root: DeclarationId,
        node: PlaceId,
        entries: impl Iterator<Item = &'e CheckedStatePath>,
    ) -> Option<PlaceId> {
        let tree = EntryTree::of(entries.filter(|entry| entry.root == root));
        self.graph().ending_in(
            node,
            &|_| tree.at(0),
            &|above, step| tree.below(above, step, PageBesideFilled::Covered),
            &|one| one != Beside::Covered,
        )
    }

    /// The nodes, those whose paths have the longest common beginning first:
    /// a wider one is then asked for only what the ones below it leave.
    fn deepest_first(&self, nodes: &EffectNodes) -> Vec<(DeclarationId, PlaceId)> {
        let mut found = nodes
            .iter()
            .map(|(root, node)| (self.common(*root, *node), (*root, *node)))
            .collect::<Vec<_>>();
        found.sort_by(|(one, _), (other, _)| {
            other
                .steps
                .len()
                .cmp(&one.steps.len())
                .then_with(|| one.cmp(other))
        });
        found.into_iter().map(|(_, node)| node).collect()
    }

    /// The entries of `declared` that [EFF-2] finds in `exhibited`.
    fn exhibited_entries(&self, declared: &EffectRow, exhibited: &EffectSet) -> EffectRow {
        let reads = declared.reads.iter().filter(|entry| {
            self.exhibits(entry, &exhibited.reads) || self.exhibits(entry, &exhibited.writes)
        });
        let writes = declared
            .writes
            .iter()
            .filter(|entry| self.exhibits(entry, &exhibited.writes));
        EffectRow {
            reads: reads.cloned().collect(),
            writes: writes.cloned().collect(),
            allocates: false,
        }
    }

    /// The entries of `suggested` that cover an access of `exhibited` which
    /// `declared` leaves uncovered, each with whether it is a write: those
    /// that cover such a read first, each part in the order of the first such
    /// path. A `writes` entry answers for a read before a `reads` entry does.
    pub(super) fn missing(
        &self,
        exhibited: &EffectSet,
        suggested: &EffectRow,
        declared: &EffectRow,
    ) -> Vec<(bool, CheckedStatePath)> {
        let mut found = Vec::new();
        let either = || declared.reads.iter().chain(&declared.writes);
        for entry in &suggested.writes {
            let read = self.first(&exhibited.reads, entry, either(), std::iter::empty());
            let first = match read {
                Some(path) => Some((false, path)),
                None => self
                    .first(
                        &exhibited.writes,
                        entry,
                        declared.writes.iter(),
                        std::iter::empty(),
                    )
                    .map(|path| (true, path)),
            };
            found.extend(first.map(|first| (first, (true, entry))));
        }
        for entry in &suggested.reads {
            let first = self.first(&exhibited.reads, entry, either(), suggested.writes.iter());
            found.extend(first.map(|path| ((false, path), (false, entry))));
        }
        found.sort();
        found
            .into_iter()
            .map(|(_, (write, entry))| (write, entry.clone()))
            .collect()
    }

    /// The first path of `nodes` that `entry` covers and none of `declared`
    /// and `others` does.
    fn first<'e>(
        &self,
        nodes: &EffectNodes,
        entry: &'e CheckedStatePath,
        declared: impl Iterator<Item = &'e CheckedStatePath>,
        others: impl Iterator<Item = &'e CheckedStatePath>,
    ) -> Option<CheckedStatePath> {
        let of = |one: &&CheckedStatePath| one.root == entry.root;
        let trees = [
            EntryTree::of([entry]),
            EntryTree::of(declared.filter(of)),
            EntryTree::of(others.filter(of)),
        ];
        nodes
            .iter()
            .filter(|(root, _)| *root == entry.root)
            .filter_map(|(root, node)| {
                let asked = self.graph().ending_in(
                    *node,
                    &|_| trees.each_ref().map(|tree| tree.at(0)),
                    &|above: Standing, step| {
                        let mut at = above;
                        for (one, tree) in at.iter_mut().zip(&trees) {
                            *one = tree.below(*one, step, PageBesideFilled::Covered);
                        }
                        at
                    },
                    &|[entry, declared, others]| {
                        entry == Beside::Covered
                            && declared != Beside::Covered
                            && others != Beside::Covered
                    },
                )?;
                Some(self.least(*root, asked))
            })
            .min()
    }
}

#[cfg(test)]
mod tests {
    use super::super::effect_set::tests::{Lcg, access, covers, entries};
    use super::*;

    /// The entries of `suggested` that `declared` lacks, as the listed paths
    /// give them: each uncovered read and then each uncovered write, in
    /// order, is named by the entry that covers it.
    fn listed_missing(
        reads: &[CheckedStatePath],
        writes: &[CheckedStatePath],
        suggested: &EffectRow,
        declared: &EffectRow,
    ) -> Vec<(bool, CheckedStatePath)> {
        let under = |path: &CheckedStatePath, entries: &[CheckedStatePath]| {
            entries.iter().find(|entry| covers(entry, path)).cloned()
        };
        let mut found = Vec::new();
        let reads = reads.iter().filter(|path| {
            under(path, &declared.reads).is_none() && under(path, &declared.writes).is_none()
        });
        let writes = writes
            .iter()
            .filter(|path| under(path, &declared.writes).is_none());
        for (write, path) in reads
            .map(|path| (false, path))
            .chain(writes.map(|path| (true, path)))
        {
            let entry = under(path, &suggested.writes)
                .map(|entry| (true, entry))
                .or_else(|| {
                    under(path, &suggested.reads)
                        .filter(|_| !write)
                        .map(|entry| (false, entry))
                })
                .expect("a suggested entry covers each path");
            if !found.contains(&entry) {
                found.push(entry);
            }
        }
        found
    }

    /// Over random accesses, a suggestion that lists its paths is the one
    /// the listed paths give, and lacks and names the same entries; and one
    /// that lists none is a row [EFF-2] accepts, no entry of which another
    /// covers, that keeps what it can of the declared row.
    #[test]
    fn a_suggestion_on_the_graph_agrees_with_the_listed_paths() {
        let mut random = Lcg(1775);
        let (mut folded, mut lacking) = (0, 0);
        for case in 0..6000 {
            let graph = EffectGraph::default();
            let mut effects = EffectSet::NONE;
            let (mut reads, mut writes) = (Vec::new(), Vec::new());
            for _ in 0..2 {
                let (nodes, listed) = access(&mut random, &graph);
                nodes.into_iter().for_each(|one| effects.add_read(one));
                reads.extend(listed);
                let (nodes, listed) = access(&mut random, &graph);
                nodes
                    .into_iter()
                    .for_each(|one| effects.add_consumption(one));
                writes.extend(listed);
            }
            let declared = EffectRow {
                reads: entries(&mut random, &reads, &writes),
                writes: entries(&mut random, &writes, &reads),
                allocates: false,
            };
            let row = graph.row(&effects, Listing::Rejection);
            let exact = graph.suggestion_within(&effects, Some(&declared), usize::MAX);
            assert!(!exact.folded);
            assert_eq!(
                exact.row,
                Checker::suggested_effect_row(&row),
                "case {case}"
            );
            let missing = graph.missing(&effects, &exact.row, &declared);
            assert_eq!(
                missing,
                listed_missing(&row.reads, &row.writes, &exact.row, &declared),
                "case {case}: {row:?} beside {declared:?}"
            );
            lacking += usize::from(missing.len() > 1);

            let wide = graph.suggestion_within(&effects, Some(&declared), 0);
            assert!(graph.matches(&wide.row, &effects), "case {case}: {wide:?}");
            assert_eq!(
                wide.row,
                Checker::suggested_effect_row(&wide.row),
                "case {case}"
            );
            assert_eq!(
                graph.missing(&effects, &wide.row, &declared),
                listed_missing(&row.reads, &row.writes, &wide.row, &declared),
                "case {case}: {row:?} beside {declared:?}"
            );
            if !wide.folded {
                assert_eq!(wide.row, exact.row, "case {case}");
                continue;
            }
            folded += 1;
            let kept = |entry: &CheckedStatePath, wide: &[CheckedStatePath]| {
                wide.iter().any(|one| covers(one, entry))
            };
            for entry in &declared.writes {
                assert!(
                    kept(entry, &wide.row.writes) || !graph.exhibits(entry, &effects.writes),
                    "case {case}: {entry:?} beside {wide:?}"
                );
            }
        }
        eprintln!("{folded} rows of common beginnings, {lacking} that lack several entries");
        assert!(folded >= 500 && lacking >= 500);
    }
}
