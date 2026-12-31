//! Which members may be overlapped together [PAR-1, PAR-2]: the runs of
//! adjacent statements and the counted loops of one function, each judged
//! alone (`alone`) beside those permitted around it.
//!
//! The layers are judged from the outside in, along walks of the fact
//! sources: one of the whole function, and one of each permitted layer with
//! its members alone, which gives what is inside it the state it begins with.
//! A layer is permitted where the accesses of its members are apart and every
//! obligation of a member that a member before may answer is derived without
//! it.
//!
//! A layer also takes facts away from what is around it: the header
//! invariants of its loop, and what one statement of its run gives the next.
//! So once the layers inside an outermost one are judged, the separation
//! each of them rests on is judged again, in one walk with the members of all
//! of them alone together. Where one is no longer derived the outermost
//! permission is kept, and the layers inside it are judged again one by one
//! in source order, each beside those kept before it: a layer that takes away
//! what one around it rests on has no permission. Facts taken away together
//! separate no more than fewer of them do, so where the first judgment
//! succeeds the second would keep the same layers.
//!
//! A run holds as many adjacent statements as are apart from all those before
//! them in it. Two statements of which the second did not join the first one's
//! run may still be overlapped in place of the runs they are in: such a
//! crossing pair is judged last, beside every layer permitted around it and
//! inside its statements, and gives way to all of them. Each of those was
//! judged without it, so what its second statement owes is judged again with
//! the members of all of them alone, the invariants of its loops included.
//! Those inside one permission are judged together, and each half of them apart
//! where that fails. One inside no permission is judged before the crossing
//! pairs inside its own statements, which then are inside a permission too.
//!
//! What lowering asks beside the permissions is answered last, of all that
//! stay (`answers`).

mod answers;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::super::sources::Gap;
use super::super::state::{State, StateFailure};
use super::accumulate::Summaries;
use super::alone::{Alone, Cut, Found, Judged, Layer, Loop, Pause, Start, Walked, copied};
use super::judge::{self, Decide, Facts};
use super::members::Tree;
use super::{Apart, Overlapping, Permissions, Read, Resting, Verdict, apart};
use crate::NodePath;
use crate::ir::IrRegionId;
use crate::semantic::model::CheckedLoopId;
use crate::semantic::overlap::storage::CalleeBoundary;

/// A counted loop, by its region and its id.
type CountedLoop = (IrRegionId, CheckedLoopId);

/// Two adjacent statements, or a counted loop.
#[derive(Clone, Copy, Debug)]
struct Item {
    kind: Kind,
    /// Its place among the pairs or the loops of the function.
    number: usize,
    /// Whether its verdict is not known yet.
    open: bool,
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    Pair(IrRegionId, IrRegionId),
    Loop(IrRegionId, CheckedLoopId),
}

impl Item {
    /// The statement it begins with.
    const fn region(&self) -> IrRegionId {
        match self.kind {
            Kind::Pair(region, _) | Kind::Loop(region, _) => region,
        }
    }

    /// The layer the pair is where it is overlapped; none for a loop.
    fn overlapped(&self) -> Option<Cut> {
        match self.kind {
            Kind::Pair(first, second) => Some(Cut {
                layer: Layer::Run(vec![first, second]),
                kept_after: Vec::new(),
            }),
            Kind::Loop(..) => None,
        }
    }
}

/// A permitted layer with what is inside it being judged.
struct Frame<'x, 'f> {
    start: &'x Start<'f>,
    cut: &'x Cut,
    /// The invariants of loops inside its members that they do not derive.
    withheld: &'x [NodePath],
    up: Option<&'x Frame<'x, 'f>>,
}

impl<'x, 'f> Frame<'x, 'f> {
    /// The layers around what is inside it, from the outside in.
    fn path(&self) -> Vec<&Self> {
        let mut path = std::iter::successors(Some(self), |frame| frame.up).collect::<Vec<_>>();
        path.reverse();
        path
    }

    fn cuts(&self) -> Vec<&'x Cut> {
        self.path().iter().map(|frame| frame.cut).collect()
    }

    /// The cuts the state it starts from has.
    fn around(&self) -> Vec<&'x Cut> {
        let mut around = self.cuts();
        around.pop();
        around
    }
}

/// The verdict of each separation certificate of the function `read`, by its
/// loop [PAR-3]. The permissions of the function bear on none of them. A
/// failure of the function's state is the gap of every one.
pub(crate) fn certificates(read: Read<'_>) -> BTreeMap<CheckedLoopId, Apart> {
    verdicts(read).unwrap_or_else(|failure| {
        let loops = read.function.range_facts.loops.iter();
        loops
            .filter(|(_, counted)| counted.apart.is_some())
            .map(|(id, _)| (*id, Apart::Gap(failure.0.clone())))
            .collect()
    })
}

fn verdicts(read: Read<'_>) -> Result<BTreeMap<CheckedLoopId, Apart>, StateFailure> {
    let state = read.state()?;
    let tree = Tree::new(read.form, read.function, &state);
    let found = Found::default();
    let mut layers = Layers::new(read, &tree, &found);
    layers.certified()?;
    let Layers {
        mut certificates, ..
    } = layers;
    Ok(tree
        .counted_loops()
        .into_iter()
        .filter_map(|(region, id)| Some((id, certificates.remove(&region)?)))
        .collect())
}

/// The permissions of one function being judged.
pub(super) struct Layers<'a, 'f> {
    alone: Alone<'a, 'f>,
    /// In source order, a pair before the loop its first statement is, and
    /// that before what is inside it.
    items: Vec<Item>,
    pairs: Vec<Option<Verdict>>,
    loops: Vec<Option<Verdict>>,
    /// The verdict of each separation certificate, its own loop alone
    /// judged alone, by the loop's region.
    certificates: HashMap<IrRegionId, Apart>,
    /// The permitted layers, each after those around it.
    granted: Vec<Cut>,
    /// The pairs of the last statement of a run and the next one that are apart
    /// by themselves, not yet judged beside the layers permitted.
    crossing: Vec<Item>,
    /// Those that stay permitted.
    crossed: Vec<Cut>,
}

impl<'a, 'f> Layers<'a, 'f> {
    pub(super) fn new(read: Read<'f>, tree: &'a Tree<'f>, found: &'a Found) -> Self {
        Self {
            alone: Alone { read, tree, found },
            items: Vec::new(),
            pairs: Vec::new(),
            loops: Vec::new(),
            certificates: HashMap::new(),
            granted: Vec::new(),
            crossing: Vec::new(),
            crossed: Vec::new(),
        }
    }

    /// The next adjacent pair of the function, to be judged where `open`.
    pub(super) fn pair(&mut self, (first, second): (IrRegionId, IrRegionId), open: bool) {
        let number = self.pairs.len();
        self.items.push(Item {
            kind: Kind::Pair(first, second),
            number,
            open,
        });
        self.pairs.push(None);
    }

    /// The next counted loop of the function, to be judged where `open`.
    pub(super) fn counted(&mut self, (region, id): (IrRegionId, CheckedLoopId), open: bool) {
        let number = self.loops.len();
        self.items.push(Item {
            kind: Kind::Loop(region, id),
            number,
            open,
        });
        self.loops.push(None);
    }

    /// Judges what is left and gives `permissions` the verdicts, the runs and
    /// what lowering asks of them, with the callees' boundaries `rows`.
    pub(super) fn judge(
        mut self,
        rows: &[CalleeBoundary],
        summaries: &mut Summaries<'_, '_>,
        permissions: &mut Permissions,
    ) {
        self.items
            .sort_by_key(|item| (item.region().0, matches!(item.kind, Kind::Loop(..))));
        // A walk that fails here fails again below, where it is reported.
        if self.deep()
            && let Ok(found) = self.alone.in_order()
        {
            self.alone.found.contradicted.get_or_init(|| Rc::new(found));
        }
        if let Err(failure) = self.certified() {
            for (region, id) in self.alone.tree.counted_loops() {
                if self.certificate(id) {
                    self.certificates
                        .entry(region)
                        .or_insert_with(|| Apart::Gap(failure.0.clone()));
                }
            }
        }
        // A certificate that holds establishes the disjointness [PAR-2] asks
        // for [PAR-3], whatever the accesses give without its steps.
        for item in &mut self.items {
            if let Kind::Loop(region, _) = item.kind
                && self.certificates.get(&region) == Some(&Apart::Holds)
                && !matches!(permissions.loops[item.number].verdict, Verdict::Excluded(_))
            {
                item.open = true;
            }
        }
        let failed = self
            .level(None, false, summaries)
            .and_then(|()| self.outermost_crossing(summaries))
            .err();
        if failed.is_some() {
            self.granted.clear();
            self.crossed.clear();
        }
        for item in &self.items {
            let (judged, verdict) = match item.kind {
                Kind::Pair(..) => (
                    &self.pairs[item.number],
                    &mut permissions.pairs[item.number].verdict,
                ),
                Kind::Loop(region, _) => {
                    let counted = &mut permissions.loops[item.number];
                    counted.apart = self.certificates.get(&region).cloned();
                    (&self.loops[item.number], &mut counted.verdict)
                }
            };
            if !item.open {
                continue;
            }
            if let Some(failure) = &failed {
                *verdict = Verdict::Rests(Resting::Failed(failure.0.clone()));
            } else if let Some(judged) = judged {
                verdict.clone_from(judged);
            }
        }
        for cut in &self.granted {
            if let Layer::Run(members) = &cut.layer {
                permissions.runs.push(
                    members
                        .iter()
                        .filter_map(|member| self.alone.tree.node(*member))
                        .collect(),
                );
            }
        }
        permissions
            .runs
            .sort_by(|left, right| left[0].components().cmp(right[0].components()));
        self.answer(rows, summaries, permissions);
    }

    /// Whether the members to be judged alone hold the function's instructions
    /// more than twice over, one inside another: then asking once, in a walk of
    /// the whole function in order, where the facts are contradictory costs
    /// less than asking in the walk of each.
    fn deep(&self) -> bool {
        let tree = self.alone.tree;
        let inside = self
            .items
            .iter()
            .filter(|item| item.open)
            .map(|item| match item.kind {
                Kind::Pair(_, member) | Kind::Loop(member, _) => tree.statement(member).len(),
            })
            .sum::<usize>();
        let whole = self
            .alone
            .read
            .form
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum::<usize>();
        inside > 2 * whole
    }

    /// Whether the loop `id` carries a separation certificate.
    fn certificate(&self, id: CheckedLoopId) -> bool {
        let loops = &self.alone.read.function.range_facts.loops;
        loops
            .get(&id)
            .is_some_and(|counted| counted.apart.is_some())
    }

    /// Judges each separation certificate with its own loop judged alone
    /// [PAR-3].
    fn certified(&mut self) -> Result<(), StateFailure> {
        let alone = self.alone;
        let loops = alone.tree.counted_loops();
        let pauses = loops
            .iter()
            .enumerate()
            .filter(|(_, (_, id))| self.certificate(*id))
            .filter_map(|(item, (region, _))| {
                Some(Pause {
                    at: alone.tree.begins(*region)?,
                    item,
                })
            })
            .collect::<Vec<_>>();
        if pauses.is_empty() {
            return Ok(());
        }
        let function = alone.fresh()?;
        let whole = Walked {
            start: &function,
            around: &[],
            cuts: &[],
            withheld: &[],
        };
        let certificates = &mut self.certificates;
        alone.sweep(whole, None, &pauses, &mut |state, unformed, item| {
            let (region, id) = loops[item];
            let start = Start {
                state: copied(state),
                unformed: unformed.to_vec(),
            };
            let cut = Cut {
                layer: Layer::Loop(Loop {
                    id,
                    region,
                    certified: true,
                }),
                kept_after: Vec::new(),
            };
            let walked = Walked {
                start: &start,
                around: &[],
                cuts: &[&cut],
                withheld: &[],
            };
            let verdict = alone
                .view(walked, &[region], |judged| {
                    Ok(apart::judge(alone.read, alone.tree, (region, id), judged))
                })
                .map_or_else(
                    |failure| Some(Apart::Gap(failure.0)),
                    |(verdict, _)| verdict,
                );
            certificates.extend(verdict.map(|verdict| (region, verdict)));
            Ok(())
        })
    }

    /// Whether `region`, the statement a layer or an item begins with, is
    /// inside the members of `layer`; `counted` where it is a loop's own.
    fn inside(&self, layer: &Layer, region: IrRegionId, counted: bool) -> bool {
        let tree = self.alone.tree;
        match layer {
            Layer::Loop(outer) => tree.within(region, outer.region),
            Layer::Run(members) => members
                .iter()
                .any(|member| tree.within(region, *member) || (counted && region == *member)),
        }
    }

    fn cut_inside(&self, layer: &Layer, cut: &Cut) -> bool {
        self.inside(
            layer,
            cut.layer.statements()[0],
            matches!(cut.layer, Layer::Loop(_)),
        )
    }

    fn item_inside(&self, layer: &Layer, item: &Item) -> bool {
        self.inside(layer, item.region(), matches!(item.kind, Kind::Loop(..)))
    }

    fn verdict(&mut self, item: &Item) -> &mut Option<Verdict> {
        match item.kind {
            Kind::Pair(..) => &mut self.pairs[item.number],
            Kind::Loop(..) => &mut self.loops[item.number],
        }
    }

    fn undecided(&self, item: &Item) -> bool {
        item.open
            && match item.kind {
                Kind::Pair(..) => self.pairs[item.number].is_none(),
                Kind::Loop(..) => self.loops[item.number].is_none(),
            }
    }

    /// Judges the items inside `frame`, or all of the function's with none.
    /// Each layer permitted there is judged against those around it as it is
    /// found where `strict`, and with all the others afterwards otherwise.
    fn level(
        &mut self,
        frame: Option<&Frame<'_, 'f>>,
        strict: bool,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        let alone = self.alone;
        let pauses = self
            .items
            .iter()
            .enumerate()
            .filter(|(_, item)| {
                self.undecided(item)
                    && frame.is_none_or(|frame| self.item_inside(&frame.cut.layer, item))
            })
            .filter_map(|(number, item)| {
                Some(Pause {
                    at: alone.tree.begins(item.region())?,
                    item: number,
                })
            })
            .collect::<Vec<_>>();
        if pauses.is_empty() {
            return Ok(());
        }
        let before = self.granted.len();
        // Each item in the order the walk reaches it, or in source order
        // where which is judged first matters.
        let mut found = Vec::new();
        let mut each = |layers: &mut Self,
                        state: &State<'f>,
                        unformed: &[Gap],
                        item: usize|
         -> Result<(), StateFailure> {
            if layers.passed(before, item) {
                return Ok(());
            }
            let start = Start {
                state: copied(state),
                unformed: unformed.to_vec(),
            };
            if strict {
                found.push((item, start));
            } else {
                layers.item(item, &start, frame, false, summaries)?;
            }
            Ok(())
        };
        match frame {
            None => {
                let function = alone.fresh()?;
                let whole = Walked {
                    start: &function,
                    around: &[],
                    cuts: &[],
                    withheld: &[],
                };
                alone.sweep(whole, None, &pauses, &mut |state, unformed, item| {
                    each(self, state, unformed, item)
                })?;
            }
            Some(frame) => {
                let walked = Walked {
                    start: frame.start,
                    around: &frame.around(),
                    cuts: &[frame.cut],
                    withheld: frame.withheld,
                };
                let over = frame.cut.layer.statements();
                alone.sweep(walked, Some(over), &pauses, &mut |state, unformed, item| {
                    each(self, state, unformed, item)
                })?;
            }
        }
        found.sort_by_key(|(item, _)| *item);
        for (item, start) in found {
            if !self.passed(before, item) {
                self.item(item, &start, frame, true, summaries)?;
            }
        }
        Ok(())
    }

    /// Whether `item` was decided since the walk it is of began, when
    /// `before` layers were permitted, or is inside a layer permitted since.
    fn passed(&self, before: usize, item: usize) -> bool {
        let item = &self.items[item];
        !self.undecided(item)
            || self.granted[before..]
                .iter()
                .any(|cut| self.item_inside(&cut.layer, item))
    }

    /// Judges the item `number` from `start`, and what is inside the layer it
    /// gives.
    fn item(
        &mut self,
        number: usize,
        start: &Start<'f>,
        frame: Option<&Frame<'_, 'f>>,
        strict: bool,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        let item = self.items[number];
        let (cut, withheld) = match item.kind {
            Kind::Loop(region, id) => {
                self.iterations(&item, (region, id), start, frame, summaries)?
            }
            Kind::Pair(first, second) => self.run(&item, (first, second), start, frame)?,
        };
        let cut = match (cut, frame) {
            (Some(cut), Some(frame)) if strict => self.beside(&item, cut, frame, summaries)?,
            (cut, _) => cut,
        };
        let Some(cut) = cut else {
            return Ok(());
        };
        self.grant(&item, &cut);
        self.granted.push(cut.clone());
        let kept = self.granted.len();
        let inner = Frame {
            start,
            cut: &cut,
            withheld: &withheld,
            up: frame,
        };
        if frame.is_some() {
            return self.level(Some(&inner), strict, summaries);
        }
        self.level(Some(&inner), false, summaries)?;
        let resting = self.granted[kept - 1..]
            .iter()
            .filter(|outer| {
                self.granted[kept..]
                    .iter()
                    .any(|cut| self.cut_inside(&outer.layer, cut) && self.takes(cut))
            })
            .map(|outer| &outer.layer)
            .collect::<Vec<_>>();
        if self.taken(&inner, &resting, None, summaries)?.is_some() {
            self.granted.truncate(kept);
            let crossing = std::mem::take(&mut self.crossing);
            self.crossing = crossing
                .into_iter()
                .filter(|item| !self.item_inside(&cut.layer, item))
                .collect();
            for inside in self.items.clone() {
                if self.item_inside(&cut.layer, &inside) {
                    *self.verdict(&inside) = None;
                }
            }
            self.level(Some(&inner), true, summaries)?;
        }
        let (mut inside, others): (Vec<_>, Vec<_>) = std::mem::take(&mut self.crossing)
            .into_iter()
            .partition(|item| self.item_inside(&cut.layer, item));
        self.crossing = others;
        inside.sort_by_key(|item| item.region().0);
        self.crossings(&inside, start, Some(&inner), summaries)
    }

    /// Judges the crossing pairs inside no permitted run or loop, each before
    /// those inside its own statements.
    fn outermost_crossing(
        &mut self,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        let alone = self.alone;
        let mut items = std::mem::take(&mut self.crossing);
        items.sort_by_key(|item| item.region().0);
        let pauses = items
            .iter()
            .enumerate()
            .filter_map(|(number, item)| {
                Some(Pause {
                    at: alone.tree.begins(item.region())?,
                    item: number,
                })
            })
            .collect::<Vec<_>>();
        if pauses.is_empty() {
            return Ok(());
        }
        let function = alone.fresh()?;
        let whole = Walked {
            start: &function,
            around: &[],
            cuts: &[],
            withheld: &[],
        };
        alone.sweep(whole, None, &pauses, &mut |state, unformed, item| {
            self.outer_crossing(&items, &items[item], (state, unformed), summaries)
        })
    }

    /// Judges `item` of the crossing pairs `items`, with the state before it,
    /// where no other one permitted is around it, and beside it those of them
    /// inside its statements. No two of them share a statement: the second of
    /// one begins the next run, which the first of another ends.
    fn outer_crossing(
        &mut self,
        items: &[Item],
        item: &Item,
        (state, unformed): (&State<'f>, &[Gap]),
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        let Some(pair) = item.overlapped() else {
            return Ok(());
        };
        if *self.verdict(item) != Some(Verdict::Granted)
            || self
                .crossed
                .iter()
                .any(|cut| self.item_inside(&cut.layer, item))
        {
            return Ok(());
        }
        let start = Start {
            state: copied(state),
            unformed: unformed.to_vec(),
        };
        let inside = items
            .iter()
            .filter(|other| self.item_inside(&pair.layer, other))
            .copied()
            .collect::<Vec<_>>();
        // With no layer inside, it was judged beside all there are.
        if self
            .granted
            .iter()
            .any(|cut| self.cut_inside(&pair.layer, cut))
            && let Some(rests) = self.cross(std::slice::from_ref(item), &start, None, summaries)?
        {
            *self.verdict(item) = Some(Verdict::Rests(rests));
            return Ok(());
        }
        self.crossed.push(pair.clone());
        // Its second statement derives the invariants of the loops inside it.
        let frame = Frame {
            start: &start,
            cut: &pair,
            withheld: &[],
            up: None,
        };
        self.crossings(&inside, &start, Some(&frame), summaries)
    }

    /// Judges the crossing pairs `items` in order, those of each half together
    /// where all of them are not permitted together.
    fn crossings(
        &mut self,
        items: &[Item],
        start: &Start<'f>,
        outermost: Option<&Frame<'_, 'f>>,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        if items.is_empty() {
            return Ok(());
        }
        let Some(rests) = self.cross(items, start, outermost, summaries)? else {
            self.crossed
                .extend(items.iter().filter_map(Item::overlapped));
            return Ok(());
        };
        if let [item] = items {
            *self.verdict(item) = Some(Verdict::Rests(rests));
            return Ok(());
        }
        let (before, after) = items.split_at(items.len() / 2);
        self.crossings(before, start, outermost, summaries)?;
        self.crossings(after, start, outermost, summaries)
    }

    /// Why the crossing pairs `items`, each found permitted by itself, are not
    /// permitted together beside the layers permitted in `outermost`, a run, a
    /// loop or a crossing pair, whose state before it is `start`, or one of them
    /// beside those inside its two statements with none.
    ///
    /// The runs the statements of a pair are in are not overlapped where it is.
    /// Beside several pairs they are judged as if they were, which takes more
    /// away: what is permitted so each pair is permitted without them too.
    fn cross(
        &self,
        items: &[Item],
        start: &Start<'f>,
        outermost: Option<&Frame<'_, 'f>>,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<Option<Resting>, StateFailure> {
        let own = items
            .iter()
            .filter_map(Item::overlapped)
            .collect::<Vec<_>>();
        let Some(outer) = outermost.map(|outer| outer.cut).or_else(|| own.first()) else {
            return Ok(None);
        };
        let later = own
            .iter()
            .map(|pair| Layer::Run(pair.layer.statements()[1..].to_vec()))
            .collect::<Vec<_>>();
        let inside_later = |cut: &Cut| later.iter().any(|later| self.cut_inside(later, cut));
        let mut cuts = self
            .granted
            .iter()
            .chain(&self.crossed)
            .filter(|cut| {
                let shares = own.len() == 1
                    && matches!(cut.layer, Layer::Run(_))
                    && cut
                        .layer
                        .statements()
                        .iter()
                        .any(|member| own[0].layer.statements().contains(member));
                !shares && (cut.layer == outer.layer || self.cut_inside(&outer.layer, cut))
            })
            .cloned()
            .collect::<Vec<_>>();
        // The invariants of a loop inside a second statement hold after it,
        // which every iteration has then completed; `rederived` judges whether
        // they are derived here, and the pairs are refused otherwise.
        let known = outermost.map_or(&[][..], |outer| outer.withheld);
        for cut in &mut cuts {
            if let Layer::Loop(counted) = &cut.layer
                && inside_later(cut)
            {
                *cut = self.loop_cut((counted.region, counted.id), counted.certified, known);
            }
        }
        cuts.extend(own.iter().cloned());
        // Each after those around it.
        cuts.sort_by_key(|cut| {
            (
                cut.layer.statements()[0].0,
                matches!(cut.layer, Layer::Loop(_)),
            )
        });
        let resting = cuts
            .iter()
            .filter(|cut| {
                own.iter()
                    .any(|pair| cut.layer == pair.layer || self.cut_inside(&cut.layer, pair))
                    || inside_later(cut)
            })
            .map(|cut| &cut.layer)
            .collect::<Vec<_>>();
        let all = cuts.iter().collect::<Vec<_>>();
        let walked = Walked {
            start,
            around: &[],
            cuts: &all,
            withheld: known,
        };
        let (rests, withheld) = self
            .alone
            .view(walked, outer.layer.statements(), |judged| {
                self.first_separation(judged, &resting, summaries)
            })?;
        if rests.is_some() {
            return Ok(rests);
        }
        let walked = Walked {
            withheld: &withheld,
            ..walked
        };
        self.rederived(walked, &outer.layer, &own, &inside_later)
    }

    /// The first of `layers` whose separation `judged` does not derive.
    fn first_separation(
        &self,
        judged: &mut Judged<'_, '_, 'f>,
        layers: &[&Layer],
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<Option<Resting>, StateFailure> {
        for layer in layers {
            if let Some(resting) = self.separation(judged, layer, summaries)? {
                return Ok(Some(resting));
            }
        }
        Ok(None)
    }

    /// The first obligation that the second statements of the pairs `own` owe
    /// and that is not derived with the members of every layer around it judged
    /// alone together, those of `walked`, all in or of `outer`. A fact a
    /// statement before gives, or a value it writes, and the invariant of a
    /// loop around may each prove one while the other is taken away, and
    /// neither is there where both are.
    ///
    /// The later members of a run begin with the values from before its first,
    /// which only a walk of that run alone gives them. So each run around a pair
    /// or in its second statement is walked by itself, from the state the run
    /// around it leaves before it. The invariants of a loop, which its own cut
    /// leaves unjudged, are judged with the loop whole. What a walk has of an
    /// invariant of a loop before is judged here as well.
    fn rederived(
        &self,
        walked: Walked<'_, 'f>,
        outer: &Layer,
        own: &[Cut],
        inside_later: &dyn Fn(&Cut) -> bool,
    ) -> Result<Option<Resting>, StateFailure> {
        let alone = self.alone;
        let judged =
            |cut: &Cut| inside_later(cut) || own.iter().any(|pair| pair.layer == cut.layer);
        let walks = walked
            .cuts
            .iter()
            .copied()
            .filter(|cut| {
                cut.layer == *outer
                    || (matches!(cut.layer, Layer::Run(_))
                        && (judged(cut)
                            || own.iter().any(|pair| {
                                self.after_first(&cut.layer, pair.layer.statements()[0], false)
                            })))
            })
            .collect::<Vec<_>>();
        let loops = walked
            .cuts
            .iter()
            .filter(|cut| inside_later(cut))
            .filter_map(|cut| match &cut.layer {
                Layer::Loop(counted) => {
                    Some((counted.region, alone.invariants(counted.region, counted.id)))
                }
                Layer::Run(_) => None,
            })
            .filter(|(_, invariants)| !invariants.is_empty())
            .collect::<Vec<_>>();
        let settled = loops
            .iter()
            .flat_map(|(_, invariants)| invariants.clone())
            .collect::<Vec<_>>();
        // The innermost run that takes something away from `region`, or the
        // outermost layer: each is after those around it.
        let from = |region: IrRegionId, counted: bool| {
            walks
                .iter()
                .rposition(|cut| self.after_first(&cut.layer, region, counted))
                .unwrap_or(0)
        };
        let mut pauses = vec![Vec::new(); walks.len()];
        for (item, cut) in walks.iter().enumerate().skip(1) {
            let region = cut.layer.statements()[0];
            pauses[from(region, false)]
                .extend(alone.tree.begins(region).map(|at| Pause { at, item }));
        }
        for (number, (region, _)) in loops.iter().enumerate() {
            let item = walks.len() + number;
            pauses[from(*region, true)]
                .extend(alone.tree.begins(*region).map(|at| Pause { at, item }));
        }
        let mut starts = vec![None; walks.len()];
        let mut whole = 0;
        for (number, cut) in walks.iter().enumerate() {
            let before: Option<Start<'f>> = starts[number].take();
            let start = match &before {
                Some(start) => start,
                None if number == 0 => walked.start,
                None => {
                    return Ok(Some(Resting::Unjudged(
                        "the walk did not reach a run around or inside the pair".into(),
                    )));
                }
            };
            let within = |other: &&&Cut| {
                matches!(other.layer, Layer::Loop(_)) && self.cut_inside(&cut.layer, other)
            };
            let around = walked
                .cuts
                .iter()
                .copied()
                .filter(|other| self.cut_inside(&other.layer, cut))
                .collect::<Vec<_>>();
            let cuts = std::iter::once(*cut)
                .chain(walked.cuts.iter().filter(within).copied())
                .collect::<Vec<_>>();
            let own = Walked {
                start,
                around: &around,
                cuts: &cuts,
                withheld: walked.withheld,
            };
            let mut withheld = walked.withheld.to_vec();
            let over = cut.layer.statements();
            if judged(cut) {
                let (rests, given) = alone.view(own, over, |judged| {
                    alone.obligation(judged, &over[1..], &settled)
                })?;
                if rests.is_some() {
                    return Ok(rests);
                }
                withheld = given;
            }
            let mut rests = None;
            alone.sweep(
                Walked {
                    withheld: &withheld,
                    ..own
                },
                Some(over),
                &pauses[number],
                &mut |state, unformed, item| {
                    if rests.is_some() {
                        return Ok(());
                    }
                    let start = Start {
                        state: copied(state),
                        unformed: unformed.to_vec(),
                    };
                    if item < walks.len() {
                        starts[item] = Some(start);
                        return Ok(());
                    }
                    whole += 1;
                    let region = loops[item - walks.len()].0;
                    let around = walked
                        .cuts
                        .iter()
                        .copied()
                        .filter(|cut| self.inside(&cut.layer, region, true))
                        .collect::<Vec<_>>();
                    let own = Walked {
                        start: &start,
                        around: &around,
                        cuts: &[],
                        withheld: &withheld,
                    };
                    (rests, _) = alone.view(own, &[region], |judged| {
                        alone.obligation(judged, &[region], &[])
                    })?;
                    Ok(())
                },
            )?;
            if rests.is_some() {
                return Ok(rests);
            }
        }
        let missed = whole < loops.len();
        Ok(missed
            .then(|| Resting::Unjudged("the walk did not reach a loop inside the pair".into())))
    }

    /// Whether `region` is inside a member of the run `layer` after the first;
    /// `counted` as for `inside`.
    fn after_first(&self, layer: &Layer, region: IrRegionId, counted: bool) -> bool {
        let tree = self.alone.tree;
        matches!(layer, Layer::Run(members) if members[1..]
            .iter()
            .any(|member| tree.within(region, *member) || (counted && region == *member)))
    }

    /// Whether `cut` takes a fact away from what is around it.
    fn takes(&self, cut: &Cut) -> bool {
        match &cut.layer {
            Layer::Loop(counted) => !self.alone.invariants(counted.region, counted.id).is_empty(),
            Layer::Run(_) => true,
        }
    }

    /// Marks what `cut` permits.
    fn grant(&mut self, item: &Item, cut: &Cut) {
        *self.verdict(item) = Some(Verdict::Granted);
        if let Layer::Run(members) = &cut.layer {
            for other in self.items.clone() {
                if let Kind::Pair(first, second) = other.kind
                    && members.windows(2).any(|pair| pair == [first, second])
                {
                    *self.verdict(&other) = Some(Verdict::Granted);
                }
            }
        }
    }

    /// `cut`, or its longest part, beside which every permission around it
    /// stays. Where there is none, the item's verdict says what one of them
    /// rests on; the pair at the end of a part is still to be judged, by itself.
    fn beside(
        &mut self,
        item: &Item,
        cut: Cut,
        frame: &Frame<'_, 'f>,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<Option<Cut>, StateFailure> {
        if !self.takes(&cut) {
            return Ok(Some(cut));
        }
        let around = frame
            .cuts()
            .into_iter()
            .map(|cut| &cut.layer)
            .collect::<Vec<_>>();
        let Some(mut resting) = self.taken(frame, &around, Some(&cut), summaries)? else {
            return Ok(Some(cut));
        };
        let mut kept = None;
        if let Layer::Run(members) = &cut.layer {
            let mut length = 2;
            while length < members.len() {
                let part = Cut {
                    layer: Layer::Run(members[..length].to_vec()),
                    kept_after: Vec::new(),
                };
                if let Some(refused) = self.taken(frame, &around, Some(&part), summaries)? {
                    resting = refused;
                    break;
                }
                kept = Some(part);
                length += 1;
            }
        }
        if kept.is_none() {
            *self.verdict(item) = Some(Verdict::Rests(resting));
        }
        Ok(kept)
    }

    /// The first separation of one of `resting`, permitted layers in or of
    /// the outermost one around `frame`, that is no longer derived where the
    /// members of every layer permitted inside that one, and of `candidate`,
    /// are judged alone together.
    fn taken(
        &self,
        frame: &Frame<'_, 'f>,
        resting: &[&Layer],
        candidate: Option<&Cut>,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<Option<Resting>, StateFailure> {
        if resting.is_empty() {
            return Ok(None);
        }
        let outermost = frame.path()[0];
        let inner = self
            .granted
            .iter()
            .filter(|cut| self.cut_inside(&outermost.cut.layer, cut));
        let cuts = std::iter::once(outermost.cut)
            .chain(inner)
            .chain(candidate)
            .collect::<Vec<_>>();
        let walked = Walked {
            start: outermost.start,
            around: &[],
            cuts: &cuts,
            withheld: frame.withheld,
        };
        let over = outermost.cut.layer.statements();
        let (resting, _) = self.alone.view(walked, over, |judged| {
            self.first_separation(judged, resting, summaries)
        })?;
        Ok(resting)
    }

    /// The first separation of the members of `layer` that `judged` does not
    /// derive.
    fn separation(
        &self,
        judged: &mut Judged<'_, '_, 'f>,
        layer: &Layer,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<Option<Resting>, StateFailure> {
        let tree = self.alone.tree;
        match layer {
            Layer::Loop(counted) if counted.certified => {
                let verdict =
                    apart::judge(self.alone.read, tree, (counted.region, counted.id), judged);
                Ok(self.uncertified(counted.region, verdict))
            }
            Layer::Loop(counted) => {
                let verdict = judge::iterations(
                    tree,
                    judged.state,
                    counted.region,
                    summaries,
                    Decide::Standard,
                )?;
                Ok(match verdict {
                    Some((Verdict::NotGranted(overlapping), _)) => {
                        Some(self.overlaps(counted.region, Some(overlapping)))
                    }
                    _ => None,
                })
            }
            Layer::Run(members) => {
                for (position, second) in members.iter().enumerate() {
                    for first in &members[..position] {
                        let verdict = judge::statements(
                            tree,
                            judged.state,
                            (*first, *second),
                            Facts::AtEach,
                        )?;
                        if let Verdict::NotGranted(overlapping) = verdict {
                            return Ok(Some(self.overlaps(*second, Some(overlapping))));
                        }
                    }
                }
                Ok(None)
            }
        }
    }

    fn overlaps(&self, of: IrRegionId, overlapping: Option<Overlapping>) -> Resting {
        let of = self.alone.tree.node(of).unwrap_or(NodePath {
            components: Vec::new(),
        });
        Resting::Separation { of, overlapping }
    }

    /// What `verdict`, of the certificate of `region`'s loop judged without
    /// what the members before give, leaves its separation resting on.
    fn uncertified(&self, region: IrRegionId, verdict: Option<Apart>) -> Option<Resting> {
        let overlapping = match verdict {
            None | Some(Apart::Holds) => return None,
            Some(Apart::Rejects { overlapping, .. }) => Some(overlapping),
            Some(Apart::Rejected(_) | Apart::Unproved(_) | Apart::Gap(_)) => None,
        };
        Some(self.overlaps(region, overlapping))
    }

    /// The first certificate in or of one of `statements`, all members of
    /// `cut` or inside one, that does not hold where `cut` is judged alone
    /// from `start`. Each certificate's own loop is judged alone too
    /// [PAR-3], and `withheld` are the invariants the members of `cut` do not
    /// derive.
    fn inner_certificates(
        &self,
        (start, frame): (&Start<'f>, Option<&Frame<'_, 'f>>),
        cut: &Cut,
        statements: &[IrRegionId],
        withheld: &[NodePath],
    ) -> Result<Option<Resting>, StateFailure> {
        let alone = self.alone;
        let own = alone
            .tree
            .counted_loops()
            .into_iter()
            .filter(|(region, id)| {
                self.certificate(*id)
                    && statements.iter().any(|statement| {
                        region == statement || alone.tree.within(*region, *statement)
                    })
            })
            .map(|counted| (counted, self.loop_cut(counted, true, withheld)))
            .collect::<Vec<_>>();
        let judge = |certificates: &[(CountedLoop, Cut)]| {
            let cuts = std::iter::once(cut)
                .chain(certificates.iter().map(|(_, own)| own))
                .collect::<Vec<_>>();
            let around = frame.map_or_else(Vec::new, Frame::cuts);
            let walked = Walked {
                start,
                around: &around,
                cuts: &cuts,
                withheld,
            };
            let (resting, _) = alone.view(walked, cut.layer.statements(), |judged| {
                Ok(certificates.iter().find_map(|(counted, _)| {
                    self.uncertified(
                        counted.0,
                        apart::judge(alone.read, alone.tree, *counted, judged),
                    )
                }))
            })?;
            Ok::<_, StateFailure>(resting)
        };
        // Those that hold with every one of their loops judged alone at once
        // hold with their own alone.
        if own.is_empty() || (own.len() > 1 && judge(&own)?.is_none()) {
            return Ok(None);
        }
        for certificate in &own {
            if let Some(resting) = judge(std::slice::from_ref(certificate))? {
                return Ok(Some(resting));
            }
        }
        Ok(None)
    }

    /// The cut of a loop, where the members around it do not derive
    /// `withheld`.
    fn loop_cut(&self, (region, id): CountedLoop, certified: bool, withheld: &[NodePath]) -> Cut {
        let mut kept_after = self.alone.invariants(region, id);
        kept_after.retain(|site| !withheld.contains(site));
        Cut {
            layer: Layer::Loop(Loop {
                id,
                region,
                certified,
            }),
            kept_after,
        }
    }

    /// Judges two iterations of a loop [PAR-2]: its cut and the invariants
    /// withheld where they are apart and each derives its own obligations.
    fn iterations(
        &mut self,
        item: &Item,
        (region, id): CountedLoop,
        start: &Start<'f>,
        frame: Option<&Frame<'_, 'f>>,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(Option<Cut>, Vec<NodePath>), StateFailure> {
        let alone = self.alone;
        let tree = alone.tree;
        let mut cut = self.loop_cut(
            (region, id),
            true,
            frame.map_or(&[], |frame| frame.withheld),
        );
        // The obligations of a loop with no invariant of its own were judged
        // with those of the members around it.
        let owes = !alone.invariants(region, id).is_empty();
        let holds = self.certificates.get(&region) == Some(&Apart::Holds);
        let walked = Walked {
            start,
            around: &frame.map_or_else(Vec::new, Frame::cuts),
            cuts: &[&cut],
            withheld: frame.map_or(&[], |frame| frame.withheld),
        };
        let ((verdict, certified), withheld) = alone.view(walked, &[region], |judged| {
            let certificate = holds
                .then(|| apart::judge(alone.read, tree, (region, id), judged))
                .flatten();
            let certified = certificate == Some(Apart::Holds);
            let verdict = if certified {
                Verdict::Granted
            } else {
                judge::iterations(tree, judged.state, region, summaries, Decide::Standard)?
                    .map_or(Verdict::Granted, |(verdict, _)| verdict)
            };
            let verdict = match verdict {
                Verdict::Granted if owes => {
                    match alone.obligation(judged, tree.body(region), &[])? {
                        Some(resting) => Verdict::Rests(resting),
                        None => Verdict::Granted,
                    }
                }
                // Its certificate held with what the members around it take
                // away.
                Verdict::NotGranted(overlapping) if holds => Verdict::Rests(
                    self.uncertified(region, certificate)
                        .unwrap_or_else(|| self.overlaps(region, Some(overlapping))),
                ),
                verdict => verdict,
            };
            Ok((verdict, certified))
        })?;
        if let Layer::Loop(counted) = &mut cut.layer {
            counted.certified = certified;
        }
        let verdict = match verdict {
            Verdict::Granted if owes => self
                .inner_certificates((start, frame), &cut, tree.body(region), &withheld)?
                .map_or(Verdict::Granted, Verdict::Rests),
            verdict => verdict,
        };
        if verdict == Verdict::Granted {
            return Ok((Some(cut), withheld));
        }
        *self.verdict(item) = Some(verdict);
        Ok((None, withheld))
    }

    /// Judges a run that begins with two statements [PAR-1]: its cut and the
    /// invariants withheld where the two may be overlapped. Where the first
    /// is the last of a run already, only the two are judged, and the pair is
    /// one that crosses.
    fn run(
        &mut self,
        item: &Item,
        (first, second): (IrRegionId, IrRegionId),
        start: &Start<'f>,
        frame: Option<&Frame<'_, 'f>>,
    ) -> Result<(Option<Cut>, Vec<NodePath>), StateFailure> {
        let alone = self.alone;
        let tree = alone.tree;
        let last = self
            .granted
            .iter()
            .any(|cut| matches!(&cut.layer, Layer::Run(members) if members.last() == Some(&first)));
        let mut statements = vec![first, second];
        while !last && let Some(next) = tree.next(statements[statements.len() - 1]) {
            let pair = (statements[statements.len() - 1], next);
            let joins = self.items.iter().any(|item| {
                matches!(item.kind, Kind::Pair(first, second) if (first, second) == pair)
                    && self.undecided(item)
            });
            if !joins {
                break;
            }
            statements.push(next);
        }
        let walked = Walked {
            start,
            around: &frame.map_or_else(Vec::new, Frame::cuts),
            cuts: &[],
            withheld: frame.map_or(&[], |frame| frame.withheld),
        };
        let mut refused = None;
        let (accepted, withheld) = alone.run(walked, &statements, &mut |judged, position| {
            let member = statements[position];
            let mut verdict = Verdict::Granted;
            for before in &statements[..position] {
                verdict = judge::statements(tree, judged.state, (*before, member), Facts::AtEach)?;
                if verdict != Verdict::Granted {
                    break;
                }
            }
            if verdict == Verdict::Granted
                && let Some(resting) = alone.obligation(judged, &[member], &[])?
            {
                verdict = Verdict::Rests(resting);
            }
            if verdict == Verdict::Granted {
                let cut = Cut {
                    layer: Layer::Run(statements[..=position].to_vec()),
                    kept_after: Vec::new(),
                };
                if let Some(resting) =
                    self.inner_certificates((start, frame), &cut, &[member], judged.withheld)?
                {
                    verdict = Verdict::Rests(resting);
                }
            }
            let accepted = verdict == Verdict::Granted;
            if position == 1 && !accepted {
                refused = Some(verdict);
            }
            Ok(accepted)
        })?;
        if accepted < 2 {
            *self.verdict(item) = refused;
            return Ok((None, withheld));
        }
        if last {
            self.crossing.push(*item);
            *self.verdict(item) = Some(Verdict::Granted);
            return Ok((None, withheld));
        }
        statements.truncate(accepted);
        Ok((
            Some(Cut {
                layer: Layer::Run(statements),
                kept_after: Vec::new(),
            }),
            withheld,
        ))
    }
}
