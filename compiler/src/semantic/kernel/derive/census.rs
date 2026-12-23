//! The counts of #1751: what the derivation of each proof problem does, how
//! far a relation expands, and how many distinct paths a reference holder
//! names. A test build only: a test starts the counting on its thread with
//! [`start`] and takes it with [`take`]; off, every hook returns at once.
//! Counting changes no verdict: each count is made on the problem the
//! derivation formed, by runs of its own.
//!
//! The level of a problem is the least number of nested case trials
//! [`Problem::contradictory_within`] needs to prove it
//! (research/investigations/checker-case-counts).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

use super::search::Problem;
use super::Ceiling;
use super::super::relation::Relation;

/// The deepest level asked of a problem; one not proved at it is above.
pub(crate) const MAX_LEVEL: u8 = 4;
/// The level the plan recommends: a problem the full search does not prove is
/// tried up to it, so a bounded proof of an unprovable problem shows.
pub(crate) const PROBE_LEVEL: u8 = 2;
/// The case trials one bounded decision may make before its level is unknown.
pub(crate) const TRIALS: usize = 5_000;
/// [`TRIALS`], or what [`limit_trials`] set for every thread of the run.
static TRIAL_LIMIT: AtomicUsize = AtomicUsize::new(TRIALS);
/// A problem over this size, or a count over this many seconds, prints a
/// line, so that a run that exceeds its time limit names what it was counting.
const LARGE: usize = 256;
const SLOW_SECONDS: u64 = 10;

/// Set where each problem also sums its case trials without and with nested
/// joins, which takes some functions of the downstream programs past a run's
/// time.
static SUM_TRIALS: AtomicBool = AtomicBool::new(false);

/// Sums the case trials of every problem counted from now on.
pub(crate) fn sum_trials() {
    SUM_TRIALS.store(true, Ordering::Relaxed);
}

/// Lowers the case trials for a run whose problems are too slow to try
/// [`TRIALS`] times; a level beyond them is unknown.
pub(crate) fn limit_trials(trials: usize) {
    TRIAL_LIMIT.store(trials, Ordering::Relaxed);
}

/// The level of a problem the full search proves.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Level {
    At(u8),
    /// Not proved at [`MAX_LEVEL`].
    Above,
    /// The trials ran out.
    Unknown,
}

/// What was counted of one problem.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ProblemCount {
    pub(crate) kind: String,
    /// Set where the problem is over a ceiling [DER-2], and not decided.
    pub(crate) over_ceiling: bool,
    /// Its size against DER-2's atom ceiling.
    pub(crate) size: usize,
    /// The open items at its saturated root.
    pub(crate) items: usize,
    /// The cases of splits the full search examined.
    pub(crate) cases: usize,
    pub(crate) splits: usize,
    /// The most inequalities one elimination held.
    pub(crate) inequalities: usize,
    pub(crate) proved: bool,
    /// The level, for a proved problem, with a choice at a join never nested.
    pub(crate) level: Option<Level>,
    /// Proved at [`PROBE_LEVEL`] only where a join's choice may also be nested.
    pub(crate) only_with_joins: bool,
    /// The trials ran out before that was known.
    pub(crate) joins_out_of_trials: bool,
    /// A bounded proof the full search or a deeper bound denies: a defect.
    pub(crate) violation: Option<String>,
    /// The case trials of a decision at [`PROBE_LEVEL`], without and with a
    /// join's choice nested; none where they ran out.
    pub(crate) trials: Option<[Option<usize>; 2]>,
}

/// The distinct paths of one holder and root at a loop's header.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct HeaderPaths {
    /// The distinct entering places, subscripts included.
    pub(crate) entering: usize,
    /// The places of the settled description.
    pub(crate) described: usize,
    /// The static shapes that enter, and those the backedges add: a
    /// reference the loop rebinds has some added.
    pub(crate) entering_shapes: usize,
    pub(crate) added_shapes: usize,
}

/// The size of one expansion of a relation into alternatives.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Expansion {
    pub(crate) nodes: usize,
    pub(crate) alternatives: usize,
    pub(crate) literals: usize,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Counts {
    pub(crate) problems: Vec<ProblemCount>,
    pub(crate) expansions: Vec<Expansion>,
    /// By header content value and root.
    pub(crate) headers: BTreeMap<(u32, usize), HeaderPaths>,
    /// The distinct places per root of a holder at an ordinary join.
    pub(crate) joins: Vec<usize>,
    /// By header content value: what the last round of the descriptions could
    /// not count of its reference.
    pub(crate) undescribed: BTreeMap<u32, Vec<String>>,
    /// The holder of each ordinary join whose places are not known.
    pub(crate) unknown_joins: Vec<usize>,
}

thread_local! {
    static COUNTS: RefCell<Option<Counts>> = const { RefCell::new(None) };
    static INEQUALITIES: Cell<usize> = const { Cell::new(0) };
    static NESTING_JOINS: Cell<bool> = const { Cell::new(false) };
    static NESTED_LIMIT: Cell<Option<usize>> = const { Cell::new(None) };
    static NESTED_OUT_OF_TRIALS: Cell<usize> = const { Cell::new(0) };
}

/// Runs `work` with this thread's verdicts also taking a proof that nests a
/// join's choice (setting B), which a study compares with the checker's own.
/// Gives also how many of those proofs ran out of trials, each counted as no
/// proof.
pub(crate) fn nesting_joins<T>(work: impl FnOnce() -> T) -> (T, usize) {
    let kept = NESTING_JOINS.replace(true);
    NESTED_OUT_OF_TRIALS.set(0);
    let result = work();
    NESTING_JOINS.set(kept);
    (result, NESTED_OUT_OF_TRIALS.get())
}

/// Lowers the case trials of this thread's [`nesting_joins`] proofs, which a
/// test does to run them out; `None` restores the run's limit.
pub(crate) fn limit_nested_trials(trials: Option<usize>) {
    NESTED_LIMIT.set(trials);
}

/// Whether [`nesting_joins`] proves a problem the full search leaves open.
pub(crate) fn proved_nesting_joins(problem: &Problem) -> bool {
    if !(NESTING_JOINS.get() && problem.has_join_choice()) {
        return false;
    }
    let limit = NESTED_LIMIT.get().unwrap_or_else(|| TRIAL_LIMIT.load(Ordering::Relaxed));
    let answer = problem.contradictory_within(PROBE_LEVEL, true, limit);
    if answer.is_none() {
        NESTED_OUT_OF_TRIALS.set(NESTED_OUT_OF_TRIALS.get() + 1);
    }
    answer == Some(true)
}

/// Counts this thread's derivation from now on.
pub(crate) fn start() {
    COUNTS.with_borrow_mut(|counts| *counts = Some(Counts::default()));
}

/// The counts since [`start`], and no more counting on this thread.
pub(crate) fn take() -> Counts {
    COUNTS.with_borrow_mut(Option::take).unwrap_or_default()
}

pub(crate) fn active() -> bool {
    COUNTS.with_borrow(Option::is_some)
}

fn with(change: impl FnOnce(&mut Counts)) {
    COUNTS.with_borrow_mut(|counts| {
        if let Some(counts) = counts {
            change(counts);
        }
    });
}

/// Runs `work` with counting off, so that a second judgment is not counted.
pub(crate) fn paused<T>(work: impl FnOnce() -> T) -> T {
    let kept = COUNTS.with_borrow_mut(Option::take);
    let result = work();
    COUNTS.with_borrow_mut(|counts| *counts = kept);
    result
}

/// One elimination held `count` inequalities.
pub(crate) fn inequalities(count: usize) {
    INEQUALITIES.set(INEQUALITIES.get().max(count));
}

/// A problem over `ceiling`, of this size. Where a value's own definition
/// names more values than a problem holds atoms, the size is that of the
/// problem without them.
pub(crate) fn over_ceiling(ceiling: Ceiling, size: usize) {
    with(|counts| {
        counts.problems.push(ProblemCount {
            over_ceiling: true,
            size,
            kind: format!("over {ceiling:?}"),
            ..ProblemCount::default()
        });
    });
}

/// Counts one problem about to be decided, `kind` naming what posed it.
pub(crate) fn problem(kind: &str, problem: &Problem) {
    if !active() {
        return;
    }
    let size = problem.size();
    if size > LARGE {
        println!("CENSUS counting kind={kind} size={size}");
    }
    let started = Instant::now();
    let count = paused(|| count(kind, problem));
    let seconds = started.elapsed().as_secs();
    if size > LARGE || seconds >= SLOW_SECONDS {
        println!(
            "CENSUS counted kind={kind} size={size} items={} cases={} proved={} level={:?} seconds={seconds}",
            count.items, count.cases, count.proved, count.level
        );
    }
    with(|counts| counts.problems.push(count));
}

/// What one problem counts.
pub(crate) fn count(kind: &str, problem: &Problem) -> ProblemCount {
    count_with(kind, problem, &|level, joins| problem.contradictory_within(level, joins, TRIAL_LIMIT.load(Ordering::Relaxed)))
}

/// [`count`] with the bounded decision given, which a test replaces by a
/// wrong one to show the counts' own check names it.
fn count_with(kind: &str, problem: &Problem, bounded: &dyn Fn(u8, bool) -> Option<bool>) -> ProblemCount {
    INEQUALITIES.set(0);
    let (proved, work) = problem.contradictory();
    let inequalities = INEQUALITIES.get();
    let mut count = ProblemCount {
        kind: kind.to_owned(),
        size: problem.size(),
        items: problem.open_items(),
        cases: work.cases,
        splits: work.splits,
        inequalities,
        proved,
        ..ProblemCount::default()
    };
    if proved {
        let level = level_of(bounded);
        if let Level::At(level) = level
            && level < MAX_LEVEL
            && bounded(level + 1, false) == Some(false)
        {
            count.violation = Some(format!("proved at level {level} and not at {}", level + 1));
        }
        count.level = Some(level);
    } else if let Some(level) = (0..=PROBE_LEVEL).find(|level| bounded(*level, false) == Some(true)) {
        count.violation = Some(format!("proved at level {level} and not by the full search"));
    }
    let settled = matches!(count.level, Some(Level::At(level)) if level <= PROBE_LEVEL);
    if !settled && problem.has_join_choice() {
        let nested = bounded(PROBE_LEVEL, true);
        count.only_with_joins = nested == Some(true);
        count.joins_out_of_trials = nested.is_none();
    }
    let limit = TRIAL_LIMIT.load(Ordering::Relaxed);
    if SUM_TRIALS.load(Ordering::Relaxed) {
        count.trials = Some([false, true].map(|joins| {
            let (answer, used) = problem.trials_within(PROBE_LEVEL, joins, limit);
            answer.is_some().then_some(used)
        }));
    }
    count
}

/// The least level at which the problem is proved.
fn level_of(bounded: &dyn Fn(u8, bool) -> Option<bool>) -> Level {
    for level in 0..=MAX_LEVEL {
        match bounded(level, false) {
            Some(true) => return Level::At(level),
            Some(false) => {}
            None => return Level::Unknown,
        }
    }
    Level::Above
}

/// A relation expanded into `alternatives` alternatives of `literals`
/// literals in all.
pub(crate) fn expansion<V>(relation: &Relation<V>, alternatives: usize, literals: usize) {
    with(|counts| {
        counts.expansions.push(Expansion {
            nodes: nodes(relation),
            alternatives,
            literals,
        });
    });
}

fn nodes<V>(relation: &Relation<V>) -> usize {
    match relation {
        Relation::Not(inner) => 1 + nodes(inner),
        Relation::And(parts) | Relation::Or(parts) => 1 + parts.iter().map(nodes).sum::<usize>(),
        _ => 1,
    }
}

/// A holder's paths at one root of a loop's header; a header solved in
/// several rounds keeps the greatest of each.
pub(crate) fn header(key: (u32, usize), paths: HeaderPaths) {
    with(|counts| {
        let kept = counts.headers.entry(key).or_default();
        kept.entering = kept.entering.max(paths.entering);
        kept.described = kept.described.max(paths.described);
        kept.entering_shapes = kept.entering_shapes.max(paths.entering_shapes);
        kept.added_shapes = kept.added_shapes.max(paths.added_shapes);
    });
}

/// What a round of the descriptions could not count of the reference of header
/// content `content`; nothing clears what an earlier round said.
pub(crate) fn undescribed(content: u32, unknown: Vec<String>) {
    with(|counts| {
        if unknown.is_empty() {
            counts.undescribed.remove(&content);
        } else {
            counts.undescribed.insert(content, unknown);
        }
    });
}

/// The places holder `holder` names after an ordinary join are not known.
pub(crate) fn unknown_join(holder: usize) {
    with(|counts| counts.unknown_joins.push(holder));
}

/// The distinct places a holder names at one root after an ordinary join.
pub(crate) fn join(places: usize) {
    with(|counts| counts.joins.push(places));
}

#[cfg(test)]
mod tests;
