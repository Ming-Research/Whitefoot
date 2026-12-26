//! A recorder of what the overlap permission reads, for the compiler's
//! tests, and of the active permission's verdicts and footprints beside it.
//!
//! Recording is off unless a test starts it on its thread. Each analysis of
//! a function inventory then opens a group, which keeps that inventory's
//! callee rows, types and boundaries, and every analysis phase `check_form`
//! builds for it: function ids are unique within one inventory only. The
//! concrete inventory's group also takes the source spelling of each node
//! and the active checker's verdicts and footprints. When the recording
//! finishes, every group's functions are judged, twice, and a difference
//! between the two judgments is a failure. Nothing here changes a verdict. A
//! worker that [`crate::in_parallel`] starts records into the group of the
//! thread that started it.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex, PoisonError};

use super::super::sources::Names;
use super::super::sources::contracts::ContractTable;
use super::super::state::{StateFailure, Types, facts};
use crate::semantic::analysis_form::AnalysisInputs;
use super::accumulate::{Answers, Summaries};
use super::coverage::{Coverage, coverage};
use super::judge::permissions;
use super::{Bodies, Boundary, Permissions, Program, Read};
use crate::NodePath;
use crate::ir::IrFunction;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::permission::own_footprints::OwnFootprint;
use crate::semantic::overlap::storage::CalleeBoundary;
use crate::semantic::overlap::{FunctionOverlap, Permitted, ProgramOverlap};
use crate::semantic::model::{CheckedConstant, CheckedFunction, CheckedNominal, CheckedType, DerivedConst};

/// An obligation's identity across the two checkers: the README's KEY.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Key {
    pub(crate) module: String,
    pub(crate) function: String,
    pub(crate) node: String,
    pub(crate) role: &'static str,
    pub(crate) n: u32,
}

/// The source spelling of a node: its module source and its text.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Spelling {
    pub(crate) module: String,
    pub(crate) text: String,
}

/// One verdict of the active checker: a permission granted or not, or a
/// separation certificate that holds or rejects.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OldVerdict {
    pub(crate) key: Key,
    pub(crate) granted: bool,
    /// The kind of a permission's denial, with the statement form it does
    /// not judge where that is why; empty for any other verdict.
    pub(crate) denial: String,
}

/// One recorded function: its checked form, its analysis phase and what its
/// fact sources read.
struct Body {
    function: CheckedFunction,
    form: IrFunction,
    contracts: Arc<ContractTable>,
    names: Names,
}

impl Body {
    fn read<'f>(&'f self, program: &Program<'f>) -> Read<'f> {
        Read {
            function: &self.function,
            form: &self.form,
            contracts: &self.contracts,
            names: &self.names,
            callees: program.callees,
            types: program.types,
        }
    }
}

impl Bodies for BTreeMap<u32, Body> {
    fn body(&self, function: u32) -> Result<Option<(&CheckedFunction, Cow<'_, IrFunction>)>, StateFailure> {
        Ok(self.get(&function).map(|body| (&body.function, Cow::Borrowed(&body.form))))
    }
}

/// One inventory's inputs.
#[derive(Default)]
struct Group {
    callees: Vec<EntailmentCallee>,
    nominals: Vec<CheckedNominal>,
    elements: Vec<CheckedType>,
    derived_consts: Vec<DerivedConst>,
    constants: Vec<CheckedConstant>,
    boundaries: Vec<Boundary>,
    handles: Vec<bool>,
    bodies: BTreeMap<u32, Body>,
    contracts: Option<Arc<ContractTable>>,
    spellings: HashMap<NodePath, Spelling>,
    old: Option<Vec<OldVerdict>>,
    /// The active checker's runs of each function, by its id.
    old_runs: Option<BTreeMap<u32, Vec<Vec<NodePath>>>>,
    /// Each function's statements' own footprints, by its id.
    footprints: BTreeMap<u32, Vec<OwnFootprint>>,
    lowered: Option<Lowered>,
}

/// What lowering's table was formed from for the active checker, and that
/// table.
struct Lowered {
    functions: Vec<CheckedFunction>,
    rows: Vec<CalleeBoundary>,
    overlap: ProgramOverlap,
}

/// One inventory's functions as judged.
#[derive(Debug)]
pub(crate) struct GroupRecord {
    pub(crate) functions: Vec<FunctionRecord>,
    /// The active checker's verdicts, where this is the concrete inventory:
    /// under the draft's rules, which it judges nothing by, no verdict.
    pub(crate) old: Option<Vec<OldVerdict>>,
}

/// What judging one function's permissions once took.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Counts {
    /// The instructions walked and the values copied for members judged alone.
    pub(crate) walked: usize,
    pub(crate) values: usize,
    /// The facts joins went through, those placed in blocks, and those copied
    /// for a state of its own (`state::facts::counted`).
    pub(crate) joined: usize,
    pub(crate) placed: usize,
    pub(crate) copied: usize,
}

impl Counts {
    /// The counts of this thread so far.
    fn so_far() -> Self {
        let ([walked, values], [joined, placed, copied]) = (super::alone::counted::so_far(), facts::counted::so_far());
        Self { walked, values, joined, placed, copied }
    }

    fn since(self, before: Self) -> Self {
        Self {
            walked: self.walked - before.walked,
            values: self.values - before.values,
            joined: self.joined - before.joined,
            placed: self.placed - before.placed,
            copied: self.copied - before.copied,
        }
    }
}

impl std::fmt::Display for Counts {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "{} instructions walked, {} values copied, {} facts joined, {} placed, {} copied",
            self.walked, self.values, self.joined, self.placed, self.copied
        )
    }
}

/// One function's permissions.
#[derive(Debug)]
pub(crate) struct FunctionRecord {
    pub(crate) function: String,
    pub(crate) permissions: Result<Permissions, StateFailure>,
    pub(crate) counts: Counts,
    /// The runs the active checker gives the function, each statement by its
    /// node; none where it did not judge them.
    pub(crate) old_runs: Option<Vec<Vec<NodePath>>>,
    /// How the access list covers the active checker's footprints, where
    /// the group recorded them.
    pub(crate) coverage: Option<Result<Coverage, StateFailure>>,
    /// The table lowering reads for the function, formed from the active
    /// checker's permission and from this one's; none where the active
    /// checker did not judge it.
    pub(crate) overlaps: Option<[FunctionOverlap; 2]>,
    /// Each node's spelling, where the group was spelled.
    pub(crate) spellings: HashMap<NodePath, Spelling>,
}

impl FunctionRecord {
    /// The KEY of an obligation at `node`.
    pub(crate) fn key(&self, node: &NodePath, role: &'static str) -> Key {
        Key {
            module: self.spellings.get(node).map(|spelling| spelling.module.clone()).unwrap_or_default(),
            function: self.function.clone(),
            node: node_key(node),
            role,
            n: 0,
        }
    }

    /// How a node is written, with its line.
    pub(crate) fn spell(&self, node: &NodePath) -> String {
        self.spellings
            .get(node)
            .map_or_else(|| node_key(node), |spelling| spelling.text.clone())
    }
}

/// A node path as a KEY's `node`: its components joined by dots.
pub(crate) fn node_key(node: &NodePath) -> String {
    node.components
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

#[derive(Default)]
struct Recorded {
    groups: Vec<Group>,
}

/// The records of one recording, shared by the threads that record into it,
/// with the group this thread records into.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Recorded>>, Option<usize>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Arc<Mutex<Recorded>>);

impl Recording {
    pub(crate) fn start() -> Self {
        let recorded = Arc::new(Mutex::new(Recorded::default()));
        join(Some(Sink(Arc::clone(&recorded), None)));
        Self(recorded)
    }

    /// Every group's functions judged, twice.
    pub(crate) fn finish(self) -> Vec<GroupRecord> {
        let groups = std::mem::take(&mut self.0.lock().unwrap_or_else(PoisonError::into_inner).groups);
        groups.into_iter().map(judge_group).collect()
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        join(None);
    }
}

/// The recording of this thread, for a worker it starts.
pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

/// Records on this thread into `sink` from now on.
pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

/// Whether this thread records.
pub(crate) fn active() -> bool {
    SINK.with(|sink| sink.borrow().is_some())
}

/// Opens the group of one inventory's analysis on this thread.
pub(crate) fn open_group(
    callees: &[EntailmentCallee],
    types: Types<'_>,
    boundaries: Vec<Boundary>,
    handles: Vec<bool>,
) {
    SINK.with(|current| {
        let mut current = current.borrow_mut();
        let Some(Sink(recorded, group)) = current.as_mut() else {
            return;
        };
        let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
        recorded.groups.push(Group {
            callees: callees.to_vec(),
            nominals: types.nominals.to_vec(),
            elements: types.elements.to_vec(),
            derived_consts: types.derived_consts.to_vec(),
            constants: types.constants.to_vec(),
            boundaries,
            handles,
            ..Group::default()
        });
        *group = Some(recorded.groups.len() - 1);
    });
}

/// Keeps one built function's analysis phase in this thread's group, and
/// what the fact sources read.
pub(crate) fn observe(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let names = Names::of(function, form, inputs);
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(group) = recorded.groups.get_mut(group) {
        // One inventory's functions are analyzed over one table.
        let contracts = group.contracts.get_or_insert_with(|| Arc::new(inputs.contracts.clone()));
        let contracts = Arc::clone(contracts);
        group.bodies.insert(
            function.id.0,
            Body {
                function: function.clone(),
                form: form.clone(),
                contracts,
                names,
            },
        );
    }
}

/// Spells every node of this thread's group's kept functions: `spell`
/// gives a node's module source and text.
pub(crate) fn spell(spell: impl Fn(&NodePath) -> Option<Spelling>) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(group) = recorded.groups.get_mut(group) else {
        return;
    };
    let mut spellings = HashMap::new();
    for body in group.bodies.values() {
        for node in spelled(body) {
            if spellings.contains_key(node) {
                continue;
            }
            if let Some(spelling) = spell(node) {
                spellings.insert(node.clone(), spelling);
            }
        }
    }
    group.spellings.extend(spellings);
}

/// Adds the active checker's verdicts to this thread's group.
pub(crate) fn record_old(verdicts: Vec<OldVerdict>) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(group) = recorded.groups.get_mut(group) {
        group.old.get_or_insert_with(Vec::new).extend(verdicts);
    }
}

/// Adds the active checker's runs of each function, by its id, to this
/// thread's group.
pub(crate) fn record_old_runs(runs: BTreeMap<u32, Vec<Vec<NodePath>>>) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(group) = recorded.groups.get_mut(group) {
        group.old_runs.get_or_insert_with(BTreeMap::new).extend(runs);
    }
}

/// Adds each function's statements' own footprints, by its id, to this
/// thread's group.
pub(crate) fn record_footprints(footprints: BTreeMap<u32, Vec<OwnFootprint>>) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(group) = recorded.groups.get_mut(group) {
        group.footprints.extend(footprints);
    }
}

/// Keeps the table lowering reads in this thread's group, with the functions
/// and the boundaries it was formed from.
pub(crate) fn record_overlap(functions: &[CheckedFunction], rows: &[CalleeBoundary], overlap: &ProgramOverlap) {
    let Some(Sink(recorded, Some(group))) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(group) = recorded.groups.get_mut(group) {
        group.lowered = Some(Lowered {
            functions: functions.to_vec(),
            rows: rows.to_vec(),
            overlap: overlap.clone(),
        });
    }
}

/// The module source of a node, as the KEY names it: its source's file name.
pub(crate) fn module_of(display_path: &str) -> String {
    display_path
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(display_path)
        .to_owned()
}

/// The nodes of a function a report or a rejection names: its analysis
/// phase's, and its separation certificates', which no instruction holds.
fn spelled(body: &Body) -> impl Iterator<Item = &NodePath> {
    let certificates = body
        .function
        .range_facts
        .loops
        .values()
        .filter_map(|counted| counted.apart.as_ref())
        .map(|apart| &apart.node);
    body.form.analysis.nodes.iter().chain(certificates)
}

/// The permissions of a function judged twice, each time from its own
/// summaries: the first judgment where both succeed with the same
/// permissions, otherwise a failure.
fn agree(
    first: Result<Permissions, StateFailure>,
    again: Result<Permissions, StateFailure>,
) -> Result<Permissions, StateFailure> {
    match (first, again) {
        (Ok(first), Ok(again)) if first == again => Ok(first),
        (Ok(first), Ok(again)) => Err(StateFailure(format!(
            "the permission judged again differs: {first:?} then {again:?}"
        ))),
        (Ok(_), Err(StateFailure(failure))) => Err(StateFailure(format!(
            "the permission judged again fails: {failure}"
        ))),
        (Err(failure), _) => Err(failure),
    }
}

fn judge_group(group: Group) -> GroupRecord {
    let program = Program {
        callees: &group.callees,
        types: Types {
            nominals: &group.nominals,
            elements: &group.elements,
            derived_consts: &group.derived_consts,
            constants: &group.constants,
        },
        bodies: &group.bodies,
        boundaries: &group.boundaries,
        handles: &group.handles,
        rows: group.lowered.as_ref().map_or(&[], |lowered| &lowered.rows),
    };
    let mut functions = Vec::new();
    let (answers, answers_again) = (Answers::default(), Answers::default());
    let (mut summaries, mut summaries_again) = (Summaries::new(&program, &answers), Summaries::new(&program, &answers_again));
    for (id, body) in &group.bodies {
        let read = body.read(&program);
        let before = Counts::so_far();
        let first = permissions(&program, read, &mut summaries);
        let counts = Counts::so_far().since(before);
        // Counted once [#1751].
        let again = super::super::derive::census::paused(|| permissions(&program, read, &mut summaries_again));
        let permissions = agree(first, again);
        let spellings = spelled(body)
            .filter_map(|node| group.spellings.get(node).map(|spelling| (node.clone(), spelling.clone())))
            .collect();
        functions.push(FunctionRecord {
            function: body.function.name.clone(),
            permissions,
            counts,
            old_runs: group.old_runs.as_ref().map(|runs| runs.get(id).cloned().unwrap_or_default()),
            coverage: group
                .footprints
                .get(id)
                .map(|footprints| coverage(read, footprints)),
            overlaps: None,
            spellings,
        });
    }
    if let Some(lowered) = &group.lowered {
        let mut permitted = vec![Permitted::default(); lowered.functions.len()];
        for (id, record) in group.bodies.keys().zip(&functions) {
            if let (Some(permitted), Ok(permissions)) = (permitted.get_mut(*id as usize), &record.permissions) {
                *permitted = permissions.permitted();
            }
        }
        let formed = ProgramOverlap::of(&lowered.functions, &lowered.rows, permitted);
        for (id, record) in group.bodies.keys().zip(&mut functions) {
            let table = |overlap: &ProgramOverlap| overlap.functions.get(*id as usize).cloned();
            record.overlaps = table(&lowered.overlap).zip(table(&formed)).map(|(active, new)| [active, new]);
        }
    }
    GroupRecord {
        functions,
        old: group.old,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic::kernel::permission::{PairPermission, Verdict};

    fn granted() -> Permissions {
        Permissions {
            pairs: vec![PairPermission {
                first: NodePath { components: vec![0] },
                second: NodePath { components: vec![1] },
                verdict: Verdict::Granted,
            }],
            ..Permissions::default()
        }
    }

    fn failure(text: &str) -> StateFailure {
        StateFailure(text.to_owned())
    }

    /// The two judgments of one function agree only where both succeed with
    /// the same permissions.
    #[test]
    fn two_equal_judgments_agree() {
        assert_eq!(agree(Ok(granted()), Ok(granted())), Ok(granted()));
        assert_eq!(
            agree(Ok(Permissions::default()), Ok(Permissions::default())),
            Ok(Permissions::default())
        );
    }

    #[test]
    fn a_first_judgment_that_fails_fails_the_function_with_its_failure() {
        assert_eq!(
            agree(Err(failure("first")), Ok(granted())),
            Err(failure("first"))
        );
    }

    #[test]
    fn a_second_judgment_that_fails_fails_the_function_with_its_failure() {
        let Err(StateFailure(text)) = agree(Ok(Permissions::default()), Err(failure("second"))) else {
            panic!("a second judgment that fails left the function judged");
        };
        assert!(text.contains("second"), "the failure names the second judgment's: {text}");
    }

    #[test]
    fn two_judgments_that_fail_keep_the_first_failure() {
        assert_eq!(
            agree(Err(failure("first")), Err(failure("second"))),
            Err(failure("first"))
        );
    }

    #[test]
    fn two_judgments_that_succeed_with_different_permissions_fail() {
        for (first, again) in [
            (Permissions::default(), granted()),
            (granted(), Permissions::default()),
        ] {
            let Err(StateFailure(text)) = agree(Ok(first), Ok(again)) else {
                panic!("two different permissions agreed");
            };
            assert!(
                text.starts_with("the permission judged again differs: "),
                "the failure keeps its message: {text}"
            );
        }
    }
}
