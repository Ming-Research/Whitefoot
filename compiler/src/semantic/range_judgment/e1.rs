//! Experiment E1 (`research/investigations/derivation-ceiling`): the shadow
//! derivation's configuration and its counters. Instrument code of an
//! unmerged experiment branch.
//!
//! `WHITEFOOT_E1=<tsv>` (or [`open`]) makes the range walk run on every
//! function in shadow, once per configuration (baseline and chosen), posing
//! every obligation; in the chosen walk each problem is also judged the
//! reference way. The shadow's answers and counts go only to the file.
//! `WHITEFOOT_E1_TIMING=1` runs one chosen shadow walk per function, with no
//! counters and no reference, and prints the phase totals at exit through
//! [`timing_totals`]. With the file open and [`set_off`] on, no shadow walk
//! runs and the extra interval capture stays off: the rows then carry
//! today's ordinary answers alone, for comparison with the rows of a run
//! with the shadow on.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use super::solver::{AtomId, E1Measure, Literal};

/// The configurations of the shadow derivation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Config {
    /// Today's walk: operand intervals as ordinary S7 recorded them.
    Baseline,
    /// The owner's rule: operand intervals by the derivation's projection
    /// and each nonlinear row's result range on its result; join bounds;
    /// joins probed while near and never split.
    Chosen,
    /// No shadow walk: the ordinary answers alone.
    Off,
}

impl Config {
    const fn name(self) -> &'static str {
        match self {
            Self::Baseline => "baseline",
            Self::Chosen => "chosen",
            Self::Off => "off",
        }
    }
}

static OUTPUT: OnceLock<Mutex<Option<std::fs::File>>> = OnceLock::new();
static OPENED: AtomicBool = AtomicBool::new(false);
static LABEL: Mutex<String> = Mutex::new(String::new());
static OFF: AtomicBool = AtomicBool::new(false);
static CHOSEN_ONLY: AtomicBool = AtomicBool::new(false);

/// Nanoseconds spent, for the timing mode's totals.
static ORDINARY_NANOS: AtomicU64 = AtomicU64::new(0);
static WALK_NANOS: AtomicU64 = AtomicU64::new(0);
static SHADOW_NANOS: AtomicU64 = AtomicU64::new(0);

thread_local! {
    static CONFIG: Cell<Option<Config>> = const { Cell::new(None) };
    static CURRENT: RefCell<Option<(Key, BTreeSet<AtomId>)>> = const { RefCell::new(None) };
    static ACC: RefCell<BTreeMap<Key, Acc>> = const { RefCell::new(BTreeMap::new()) };
}

fn output() -> &'static Mutex<Option<std::fs::File>> {
    OUTPUT.get_or_init(|| {
        let file = std::env::var_os("WHITEFOOT_E1").and_then(|path| {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .ok()
        });
        if file.is_some() {
            OPENED.store(true, Ordering::Relaxed);
        }
        Mutex::new(file)
    })
}

/// Directs the counters to `path`, as `WHITEFOOT_E1` does.
pub fn open(path: &std::path::Path) {
    let file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .expect("E1 counter file opens");
    let mut slot = output().lock().expect("E1 output lock");
    *slot = Some(file);
    OPENED.store(true, Ordering::Relaxed);
}

/// The case or program the following rows belong to.
pub fn label(case: &str) {
    case.clone_into(&mut LABEL.lock().expect("E1 label lock"));
}

/// Whether the counters are written.
pub(crate) fn data() -> bool {
    let _ = output();
    OPENED.load(Ordering::Relaxed)
}

/// Turns the shadow off while the counters are written: rows then carry the
/// ordinary answers alone.
pub fn set_off(off: bool) {
    OFF.store(off, Ordering::Relaxed);
}

/// Runs the chosen configuration alone, with no reference: for programs
/// whose full case analysis is exponential, such as criterion (3)'s chains.
pub fn set_chosen_only(only: bool) {
    CHOSEN_ONLY.store(only, Ordering::Relaxed);
}

static ONE_PASS: AtomicBool = AtomicBool::new(false);
static NEAR_FIXED: AtomicBool = AtomicBool::new(false);

/// Instrument check only: saturation makes one pass over the choices instead
/// of repeating until nothing changes, to show that the repetition decides
/// what the chosen rule proves.
pub fn set_one_pass(on: bool) {
    ONE_PASS.store(on, Ordering::Relaxed);
}

/// Instrument check only: the values that make a join's choice near stay
/// those of the node's own literals, never grown by what a probe decides, to
/// show that nearness by stated value decides what the chosen rule proves.
pub fn set_near_fixed(on: bool) {
    NEAR_FIXED.store(on, Ordering::Relaxed);
}

static NEAR_OBLIGATION: AtomicBool = AtomicBool::new(false);

/// Instrument check only: an ordinary obligation's problem keeps only the
/// literals its goal reaches, a join bound read but not reached through, as a
/// join's own projection does; `join-reach`'s third option, to show that an
/// obligation reading everything decides what the chosen rule proves.
pub fn set_near_obligation(on: bool) {
    NEAR_OBLIGATION.store(on, Ordering::Relaxed);
}

pub(crate) fn near_obligation() -> bool {
    NEAR_OBLIGATION.load(Ordering::Relaxed)
}

static RULES_FIRST: AtomicBool = AtomicBool::new(false);

/// Exploratory: saturation fires the rules before it probes, so a record a
/// rule refutes probes no join first. The fixed point is the same; only the
/// work to reach it changes.
pub fn set_rules_first(on: bool) {
    RULES_FIRST.store(on, Ordering::Relaxed);
}

static NEWEST_FIRST: AtomicBool = AtomicBool::new(false);

/// Exploratory: saturation probes the choices newest first. The fixed point
/// is the same; only the work to reach it, or to refute early, changes.
pub fn set_newest_first(on: bool) {
    NEWEST_FIRST.store(on, Ordering::Relaxed);
}

pub(crate) fn newest_first() -> bool {
    NEWEST_FIRST.load(Ordering::Relaxed)
}

pub(crate) fn rules_first() -> bool {
    RULES_FIRST.load(Ordering::Relaxed)
}

pub(crate) fn one_pass() -> bool {
    ONE_PASS.load(Ordering::Relaxed)
}

pub(crate) fn near_fixed() -> bool {
    NEAR_FIXED.load(Ordering::Relaxed)
}

/// Whether the reference judges each problem of the chosen walk.
pub(crate) fn reference() -> bool {
    data() && !CHOSEN_ONLY.load(Ordering::Relaxed)
}

/// Whether ordinary entailment captures S7 operand intervals in every
/// function, for the shadow walk, rather than in range participants alone.
pub(crate) fn captures() -> bool {
    data() && !OFF.load(Ordering::Relaxed)
}

/// Whether the timing mode runs one uncounted shadow walk per function.
pub(crate) fn timing() -> bool {
    static TIMING: OnceLock<bool> = OnceLock::new();
    *TIMING.get_or_init(|| std::env::var_os("WHITEFOOT_E1_TIMING").is_some_and(|v| v == "1"))
}

/// The configurations each function's shadow walk runs in.
pub(crate) fn configs() -> Vec<Config> {
    if data() && OFF.load(Ordering::Relaxed) {
        vec![Config::Off]
    } else if data() && CHOSEN_ONLY.load(Ordering::Relaxed) {
        vec![Config::Chosen]
    } else if data() {
        vec![Config::Baseline, Config::Chosen]
    } else if timing() {
        vec![Config::Chosen]
    } else {
        Vec::new()
    }
}

/// The configuration of the shadow walk running on this thread, if any.
pub(crate) fn config() -> Option<Config> {
    CONFIG.with(Cell::get)
}

/// Whether derivation intervals and result ranges are used.
pub(crate) fn remedy() -> bool {
    config() == Some(Config::Chosen)
}

/// Whether the owner's join rule is in force on this thread.
pub(crate) fn chosen() -> bool {
    config() == Some(Config::Chosen)
}

/// Whether the next judgment on this thread is counted.
pub(crate) fn measuring() -> bool {
    data() && config().is_some() && CURRENT.with(|current| current.borrow().is_some())
}

/// What a counted query belongs to.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Key {
    /// Obligation records, by index, posed at one site.
    Records(Vec<usize>),
    /// A range clause owed at a site.
    Clause(String),
    /// An [OP-5] condition record, asked whether it is decided `truth`.
    Condition(usize, bool),
}

/// One obligation's accumulated counts.
#[derive(Clone, Debug, Default)]
pub(crate) struct Acc {
    pub(crate) queries: u64,
    pub(crate) refuted: u64,
    pub(crate) ref_refuted: u64,
    pub(crate) ref_queries: u64,
    pub(crate) atoms: usize,
    pub(crate) instances: usize,
    pub(crate) form_nanos: u128,
    pub(crate) judge_nanos: u128,
    pub(crate) n1: usize,
    pub(crate) n3: usize,
    pub(crate) max_cases: usize,
    pub(crate) product: u128,
    pub(crate) root_refuted: u64,
    pub(crate) nodes: usize,
    pub(crate) max_depth: usize,
    pub(crate) probes_root: usize,
    pub(crate) probes_below: usize,
    pub(crate) decided: usize,
    pub(crate) splits: [usize; 4],
    pub(crate) theory: (u64, u64, u64),
    pub(crate) open_joins: usize,
    pub(crate) near_joins: usize,
    pub(crate) ref_nodes: usize,
    pub(crate) ref_nanos: u128,
    pub(crate) notes: BTreeSet<&'static str>,
}

impl Acc {
    /// Both queries of one record, as one row's counts.
    pub(crate) fn merged(&self, other: &Self) -> Self {
        let mut notes = self.notes.clone();
        notes.extend(other.notes.iter().copied());
        let mut splits = self.splits;
        for (sum, more) in splits.iter_mut().zip(other.splits) {
            *sum += more;
        }
        Self {
            queries: self.queries + other.queries,
            refuted: self.refuted + other.refuted,
            ref_refuted: self.ref_refuted + other.ref_refuted,
            ref_queries: self.ref_queries + other.ref_queries,
            atoms: self.atoms.max(other.atoms),
            instances: self.instances.max(other.instances),
            form_nanos: self.form_nanos + other.form_nanos,
            judge_nanos: self.judge_nanos + other.judge_nanos,
            n1: self.n1.max(other.n1),
            n3: self.n3.max(other.n3),
            max_cases: self.max_cases.max(other.max_cases),
            product: self.product.max(other.product),
            root_refuted: self.root_refuted + other.root_refuted,
            nodes: self.nodes + other.nodes,
            max_depth: self.max_depth.max(other.max_depth),
            probes_root: self.probes_root + other.probes_root,
            probes_below: self.probes_below + other.probes_below,
            decided: self.decided + other.decided,
            splits,
            theory: (
                self.theory.0 + other.theory.0,
                self.theory.1 + other.theory.1,
                self.theory.2 + other.theory.2,
            ),
            open_joins: self.open_joins.max(other.open_joins),
            near_joins: self.near_joins.max(other.near_joins),
            ref_nodes: self.ref_nodes + other.ref_nodes,
            ref_nanos: self.ref_nanos + other.ref_nanos,
            notes,
        }
    }
}

/// The obligation the next judgment counts toward, until the guard drops.
pub(crate) struct Current(bool);

pub(crate) fn current(key: Key, goal: &[Literal]) -> Current {
    if !data() || config().is_none() {
        return Current(false);
    }
    let mut atoms = BTreeSet::new();
    for literal in goal {
        atoms.extend(literal.left.terms.iter().map(|(atom, _)| *atom));
        atoms.extend(literal.right.terms.iter().map(|(atom, _)| *atom));
    }
    CURRENT.with(|current| *current.borrow_mut() = Some((key, atoms)));
    Current(true)
}

impl Drop for Current {
    fn drop(&mut self) {
        if self.0 {
            CURRENT.with(|current| *current.borrow_mut() = None);
        }
    }
}

/// The goal's atoms of the counted judgment, as world atoms.
pub(crate) fn goal_atoms() -> BTreeSet<AtomId> {
    CURRENT.with(|current| {
        current
            .borrow()
            .as_ref()
            .map(|(_, atoms)| atoms.clone())
            .unwrap_or_default()
    })
}

/// Records one counted judgment of the current obligation.
pub(crate) fn judged(
    atoms: usize,
    instances: usize,
    form_nanos: u128,
    judge_nanos: u128,
    refuted: bool,
    measure: &E1Measure,
) {
    let Some(key) = CURRENT.with(|current| current.borrow().as_ref().map(|(key, _)| key.clone()))
    else {
        return;
    };
    ACC.with(|acc| {
        let mut acc = acc.borrow_mut();
        let entry = acc.entry(key).or_default();
        entry.queries += 1;
        entry.refuted += u64::from(refuted);
        if let Some(reference) = measure.reference {
            entry.ref_queries += 1;
            entry.ref_refuted += u64::from(reference);
        }
        entry.atoms = entry.atoms.max(atoms);
        entry.instances = entry.instances.max(instances);
        entry.form_nanos += form_nanos;
        entry.judge_nanos += judge_nanos;
        entry.n1 = entry.n1.max(measure.n1);
        entry.n3 = entry.n3.max(measure.n3);
        entry.max_cases = entry.max_cases.max(measure.max_cases);
        entry.product = entry.product.max(measure.product);
        entry.root_refuted += u64::from(measure.refuted_at_root);
        entry.nodes += measure.nodes;
        entry.max_depth = entry.max_depth.max(measure.max_depth);
        entry.probes_root += measure.probes_root;
        entry.probes_below += measure.probes_below;
        entry.decided += measure.decided;
        for (sum, more) in entry.splits.iter_mut().zip(measure.splits) {
            *sum += more;
        }
        entry.theory.0 += measure.theory.0;
        entry.theory.1 += measure.theory.1;
        entry.theory.2 += measure.theory.2;
        entry.open_joins = entry.open_joins.max(measure.open_joins);
        entry.near_joins = entry.near_joins.max(measure.near_joins);
        entry.ref_nodes += measure.reference_nodes;
        entry.ref_nanos += measure.reference_nanos;
        if measure.reference_capped {
            entry.notes.insert("reference-capped");
        }
    });
}

/// One join of the chosen walk.
#[derive(Clone, Debug, Default)]
pub(crate) struct JoinAcc {
    pub(crate) arms: usize,
    pub(crate) places: usize,
    pub(crate) forms: usize,
    pub(crate) projections: usize,
    pub(crate) bounds: usize,
    pub(crate) offered: usize,
    pub(crate) max_literals: usize,
    pub(crate) max_atoms: usize,
    pub(crate) over_ceiling: usize,
    pub(crate) nanos: u128,
    pub(crate) entry: bool,
}

thread_local! {
    static JOINS: RefCell<Vec<JoinAcc>> = const { RefCell::new(Vec::new()) };
    static PROJECTION: Cell<(usize, usize, usize, usize)> = const { Cell::new((0, 0, 0, 0)) };
}

/// Counts one projection's size: its literals and atoms.
pub(crate) fn projection_size(literals: usize, atoms: usize) {
    PROJECTION.with(|cell| {
        let (count, most_literals, most_atoms, over) = cell.get();
        cell.set((
            count + 1,
            most_literals.max(literals),
            most_atoms.max(atoms),
            over + usize::from(atoms > 4096),
        ));
    });
}

/// Starts counting one join's projections.
pub(crate) fn join_start() {
    PROJECTION.with(|cell| cell.set((0, 0, 0, 0)));
}

/// Records one join of the chosen walk, with the projections counted since
/// [`join_start`].
pub(crate) fn join_done(mut join: JoinAcc) {
    if !data() {
        return;
    }
    let (count, most_literals, most_atoms, over) = PROJECTION.with(Cell::get);
    join.projections = count;
    join.max_literals = most_literals;
    join.max_atoms = most_atoms;
    join.over_ceiling = over;
    JOINS.with(|joins| joins.borrow_mut().push(join));
}

/// The joins the current shadow walk recorded.
pub(crate) fn take_joins() -> Vec<JoinAcc> {
    JOINS.with(|joins| std::mem::take(&mut *joins.borrow_mut()))
}

/// Runs `judge` as today's judgment, outside the chosen rule.
pub(crate) fn as_today<T>(judge: impl FnOnce() -> T) -> T {
    let saved = CONFIG.with(Cell::get);
    CONFIG.with(|cell| cell.set(Some(Config::Baseline)));
    let value = judge();
    CONFIG.with(|cell| cell.set(saved));
    value
}

/// Records one [OP-5] question of the chosen walk: asked with the bounds
/// alone, and the reference's full judgment of it.
pub(crate) fn condition_judged(
    key: &Key,
    bounds: Result<bool, super::solver::Capacity>,
    reference: Option<(Result<super::solver::Verdict, super::solver::Capacity>, u128)>,
    nanos: u128,
) {
    if !data() {
        return;
    }
    ACC.with(|acc| {
        let mut acc = acc.borrow_mut();
        let entry = acc.entry(key.clone()).or_default();
        entry.judge_nanos += nanos;
        match bounds {
            Ok(refuted) => {
                entry.queries += 1;
                entry.refuted += u64::from(refuted);
            }
            Err(_) => {
                entry.notes.insert("bounds-capacity");
            }
        }
        if let Some((verdict, nanos)) = reference {
            entry.ref_nanos += nanos;
            match verdict {
                Ok(verdict) => {
                    entry.ref_queries += 1;
                    entry.ref_refuted += u64::from(verdict == super::solver::Verdict::Refuted);
                }
                Err(_) => {
                    entry.notes.insert("reference-capacity");
                }
            }
        }
    });
}

/// Records a reason an obligation's shadow answer is not a plain verdict.
pub(crate) fn note(key: Key, reason: &'static str) {
    if !data() || config().is_none() {
        return;
    }
    ACC.with(|acc| {
        acc.borrow_mut().entry(key).or_default().notes.insert(reason);
    });
}

/// Runs `walk` as the shadow walk of `config`, returning what it counted.
pub(crate) fn shadow<T>(config: Config, walk: impl FnOnce() -> T) -> (T, BTreeMap<Key, Acc>, u128) {
    CONFIG.with(|cell| cell.set(Some(config)));
    ACC.with(|acc| acc.borrow_mut().clear());
    JOINS.with(|joins| joins.borrow_mut().clear());
    let start = Instant::now();
    let value = walk();
    let nanos = start.elapsed().as_nanos();
    CONFIG.with(|cell| cell.set(None));
    let counted = ACC.with(|acc| std::mem::take(&mut *acc.borrow_mut()));
    SHADOW_NANOS.fetch_add(u64::try_from(nanos).unwrap_or(u64::MAX), Ordering::Relaxed);
    (value, counted, nanos)
}

/// Adds the time of one ordinary entailment analysis as it drops.
/// Only the outermost analysis on a thread counts, so a nested analysis is
/// not counted twice.
pub(crate) struct OrdinaryTimer(Option<Instant>);

thread_local! {
    static ORDINARY_DEPTH: Cell<usize> = const { Cell::new(0) };
}

impl OrdinaryTimer {
    pub(crate) fn start() -> Self {
        let depth = ORDINARY_DEPTH.with(|depth| {
            let value = depth.get();
            depth.set(value + 1);
            value
        });
        Self((depth == 0).then(Instant::now))
    }
}

impl Drop for OrdinaryTimer {
    fn drop(&mut self) {
        ORDINARY_DEPTH.with(|depth| depth.set(depth.get() - 1));
        if let Some(start) = self.0 {
            ordinary_time(start.elapsed().as_nanos());
        }
    }
}

/// Adds the time one function's ordinary entailment took.
pub(crate) fn ordinary_time(nanos: u128) {
    ORDINARY_NANOS.fetch_add(u64::try_from(nanos).unwrap_or(u64::MAX), Ordering::Relaxed);
}

/// Adds the time one function's ordinary range walk took.
pub(crate) fn walk_time(nanos: u128) {
    WALK_NANOS.fetch_add(u64::try_from(nanos).unwrap_or(u64::MAX), Ordering::Relaxed);
}

/// The totals of the ordinary entailment, the ordinary range walk and the
/// shadow walks, in nanoseconds.
pub fn timing_totals() -> (u64, u64, u64) {
    (
        ORDINARY_NANOS.load(Ordering::Relaxed),
        WALK_NANOS.load(Ordering::Relaxed),
        SHADOW_NANOS.load(Ordering::Relaxed),
    )
}

/// One row of the counter file.
pub(crate) struct Row<'a> {
    pub(crate) config: Config,
    pub(crate) scope: &'static str,
    pub(crate) prelude: bool,
    pub(crate) function: &'a str,
    pub(crate) record: String,
    pub(crate) rule: String,
    pub(crate) kind: String,
    pub(crate) site: String,
    pub(crate) ordinary: &'static str,
    pub(crate) route: String,
    pub(crate) shadow: String,
    /// The reference's verdict on the same problems, in the chosen walk.
    pub(crate) reference: String,
    pub(crate) acc: Option<&'a Acc>,
    pub(crate) walk_nanos: u128,
}

/// The header of the counter file's rows.
pub const HEADER: &str = "label\tconfig\tscope\tprelude\tfunction\trecord\trule\tkind\tsite\tordinary\troute\tshadow\treference\tqueries\trefuted\troot_refuted\tatoms\tinstances\tn1\tn3\tmax_cases\tproduct\tnodes\tmax_depth\tprobes_root\tprobes_below\tdecided\tsplit_choice\tsplit_read\tsplit_excl\tsplit_diseq\ttheory_calls\ttheory_lits\ttheory_terms\topen_joins\tnear_joins\tref_nodes\tform_ns\tjudge_ns\tref_ns\tnotes\twalk_ns\tbatch";

pub(crate) fn write(rows: &[Row<'_>]) {
    if rows.is_empty() || !data() {
        return;
    }
    let label = LABEL.lock().expect("E1 label lock").clone();
    static BATCH: AtomicU64 = AtomicU64::new(0);
    let batch = BATCH.fetch_add(1, Ordering::Relaxed);
    let mut text = String::new();
    for row in rows {
        let clean = |value: &str| value.replace(['\t', '\n'], " ");
        let default = Acc::default();
        let acc = row.acc.unwrap_or(&default);
        let notes = acc.notes.iter().copied().collect::<Vec<_>>().join(",");
        let columns: Vec<String> = vec![
            label.clone(),
            row.config.name().to_owned(),
            row.scope.to_owned(),
            u8::from(row.prelude).to_string(),
            clean(row.function),
            row.record.clone(),
            clean(&row.rule),
            clean(&row.kind),
            clean(&row.site),
            row.ordinary.to_owned(),
            row.route.clone(),
            row.shadow.clone(),
            row.reference.clone(),
            acc.queries.to_string(),
            acc.refuted.to_string(),
            acc.root_refuted.to_string(),
            acc.atoms.to_string(),
            acc.instances.to_string(),
            acc.n1.to_string(),
            acc.n3.to_string(),
            acc.max_cases.to_string(),
            acc.product.to_string(),
            acc.nodes.to_string(),
            acc.max_depth.to_string(),
            acc.probes_root.to_string(),
            acc.probes_below.to_string(),
            acc.decided.to_string(),
            acc.splits[0].to_string(),
            acc.splits[1].to_string(),
            acc.splits[2].to_string(),
            acc.splits[3].to_string(),
            acc.theory.0.to_string(),
            acc.theory.1.to_string(),
            acc.theory.2.to_string(),
            acc.open_joins.to_string(),
            acc.near_joins.to_string(),
            acc.ref_nodes.to_string(),
            acc.form_nanos.to_string(),
            acc.judge_nanos.to_string(),
            acc.ref_nanos.to_string(),
            notes,
            row.walk_nanos.to_string(),
            batch.to_string(),
        ];
        text.push_str(&columns.join("\t"));
        text.push('\n');
    }
    let mut slot = output().lock().expect("E1 output lock");
    if let Some(file) = slot.as_mut() {
        let _ = file.write_all(text.as_bytes());
    }
}
