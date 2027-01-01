//! C9, the overlap permission [PAR-1, PAR-2, PAR-3, PAR-4]: which members
//! of a strand may be executed overlapped, judged by accesses and by values.
//!
//! A member is one statement of a block or one iteration of a counted loop.
//! Its accesses are the state's access list of each instruction it holds
//! (`state::accesses`), a call's being its callee's declared row with the
//! actual paths substituted. Two accesses of which one writes are disjoint
//! where every two of their paths have a position whose steps are apart: the
//! one table of steps (`state::compare`) separates them, or the one
//! derivation (`derive::meeting`) finds the condition under which they meet
//! contradictory. Two iterations are judged in one problem for each
//! condition, each value of the loop named once per iteration. A pair that is not
//! disjoint may still be a pair of accumulating accesses of one cell, which
//! `accumulate` judges by values [PAR-4].
//!
//! - [`members`] reads the statement tree: adjacent statements, counted
//!   loops, and what excludes a member.
//! - [`judge`] judges every adjacent pair [PAR-1] and every counted loop
//!   [PAR-2] of a function, and the obligation of a loop's separation
//!   certificate [PAR-3].
//! - [`accumulate`] finds the accumulating accesses of a set of members.
//! - [`apart`] judges a counted loop's separation certificate [PAR-3].
//! - [`alone`] judges what a member establishes itself, and whether its
//!   obligations rest on more [PAR-1].
//! - [`layers`] finds which statements and loops may be overlapped together,
//!   and answers for them what lowering asks beside.
//! - [`report`] writes the permissions a function was given.
//!
//! The verdict of each separation certificate ([`layers::certificates`])
//! decides acceptance, and lowering reads the permissions of the accepted
//! functions.

pub(crate) mod accumulate;
pub(crate) mod alone;
pub(crate) mod apart;
pub(crate) mod judge;
pub(crate) mod layers;
pub(crate) mod members;
#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod report;

use std::borrow::Cow;

use super::certificate::rejection::Rejection;
use super::derive::instances::Ceiling;
use super::sources::Names;
use super::sources::contracts::ContractTable;
use super::state::accesses::AccessKind;
use super::state::{State, StateFailure, Types};
use crate::NodePath;
use crate::ir::IrFunction;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::model::{CheckedFunction, CheckedType, CheckedValue};
use crate::semantic::overlap::storage::{CallStoragePair, CalleeBoundary};
use crate::semantic::overlap::{
    AddedConflict, AddedPair, Permitted, PermittedLoop, SharedWrite,
};

/// What the permission reads of one analyzed inventory: its callee rows, its
/// types and const items, every function's analysis phase where one was
/// formed, and what each function's declared boundary reaches.
pub(crate) struct Program<'p> {
    pub(crate) callees: &'p [EntailmentCallee],
    pub(crate) types: Types<'p>,
    /// The body of each function an accumulation is followed into [PAR-4].
    pub(crate) bodies: &'p (dyn Bodies + Sync),
    /// Each function's boundary, by function id.
    pub(crate) boundaries: &'p [Boundary],
    /// Whether a value of each nominal type is or holds a handle of a shared
    /// object, by nominal id, as the type property table answers it [TYPE-12]:
    /// a type it cannot answer holds one.
    pub(crate) handles: &'p [bool],
    /// What each function's boundary says of the storage it borrows and
    /// releases, by function id.
    pub(crate) rows: &'p [CalleeBoundary],
}

impl Program<'_> {
    /// Whether a value of `ty` is or holds a handle of a shared object
    /// [PAR-1]; a type parameter's may.
    pub(crate) fn holds_handle(&self, mut ty: CheckedType) -> bool {
        while let Some(element) = ty.storage_element() {
            match self.types.element_type(element) {
                Some(element) => ty = element,
                None => return true,
            }
        }
        match ty {
            CheckedType::Nominal(id) => self.handles.get(id.0 as usize).copied().unwrap_or(true),
            CheckedType::Generic(_) => true,
            _ => false,
        }
    }
}

/// The bodies of one analyzed inventory.
pub(crate) trait Bodies {
    /// The checked form and analysis phase of `function`; none where it has no
    /// body.
    fn body(
        &self,
        function: u32,
    ) -> Result<Option<(&CheckedFunction, Cow<'_, IrFunction>)>, StateFailure>;
}

/// What the judgment of one function's members reads of it: its permissions
/// are judged in a state its fact sources have been run over [PAR-1, PAR-3].
#[derive(Clone, Copy)]
pub(crate) struct Read<'f> {
    pub(crate) function: &'f CheckedFunction,
    /// Its analysis phase.
    pub(crate) form: &'f IrFunction,
    /// The unit's contract table: the relations and certificates written in
    /// the function, and those of the types it uses.
    pub(crate) contracts: &'f ContractTable,
    /// The source text the sources' keys and payloads name things by.
    pub(crate) names: &'f Names,
    pub(crate) callees: &'f [EntailmentCallee],
    pub(crate) types: Types<'f>,
}

impl<'f> Read<'f> {
    /// Its state, which no fact source has added to.
    fn state(&self) -> Result<State<'f>, StateFailure> {
        State::new(self.form, self.function.id, self.callees, self.types)
    }
}

/// What one function's declared boundary gives a call of it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Boundary {
    /// It reaches a type whose shared-access cell is one-word cell [PAR-1].
    pub(crate) one_word: bool,
}

/// The permissions of one function.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Permissions {
    /// Each ordered pair of adjacent statements, in source order [PAR-1].
    pub(crate) pairs: Vec<PairPermission>,
    /// Each counted loop, in source order [PAR-2].
    pub(crate) loops: Vec<LoopPermission>,
    /// The statements that may be overlapped, all of one run together, two or
    /// more of them, by the first's place in source order. The runs and the
    /// granted loops are permitted together, and a granted pair that no one
    /// run holds in place of the runs its statements are in.
    pub(crate) runs: Vec<Vec<NodePath>>,
    /// The boundary of each call in a run, or in a granted pair no one run
    /// holds, and every later statement there: whether one of the two releases
    /// storage the other borrows. Two statements with none here may not be
    /// handed out together.
    pub(crate) storage: Vec<CallStoragePair>,
    /// How many ends of that storage the state named no place for.
    pub(crate) unplaced: usize,
    /// As [`LoopPermission::added`], of two statements of `storage`.
    pub(crate) added: Vec<AddedPair>,
}

impl Permissions {
    /// What lowering's table is formed from: only what is granted, and
    /// nothing of why another is not.
    pub(crate) fn permitted(&self) -> Permitted {
        Permitted {
            pairs: self
                .pairs
                .iter()
                .filter(|pair| pair.verdict == Verdict::Granted)
                .map(|pair| [pair.first.clone(), pair.second.clone()])
                .collect(),
            runs: self.runs.clone(),
            storage: self.storage.clone(),
            added: self.added.clone(),
            loops: self
                .loops
                .iter()
                .filter(|counted| counted.verdict == Verdict::Granted)
                .map(|counted| PermittedLoop {
                    statement: counted.node.clone(),
                    shared: counted.shared.clone(),
                    outlives: counted.outlives,
                    entered: counted.entered.clone(),
                    added: counted.added.clone(),
                })
                .collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PairPermission {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) verdict: Verdict,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoopPermission {
    /// The `for_stmt`.
    pub(crate) node: NodePath,
    pub(crate) verdict: Verdict,
    /// The cells the iterations accumulate, each with the access that
    /// writes it first [PAR-4].
    pub(crate) cells: Vec<Cell>,
    /// The writes that accumulate a cell two iterations may both access, so
    /// that iterations overlapped each need one of their own: every one that
    /// accumulates, also where the loop is not granted or nothing shows that
    /// no two iterations do.
    pub(crate) shared: Vec<SharedWrite>,
    /// Whether an iteration writes storage it does not create.
    pub(crate) outlives: bool,
    /// The references an iteration forms, to be written through, to entries of
    /// a map that another iteration may access too; also where nothing shows
    /// that none does.
    pub(crate) entered: Vec<NodePath>,
    /// The reads an iteration would make early were each loop inside it that
    /// may split to split, and those of the references it forms, that are not
    /// shown apart from another iteration's writes. None of them is a read of
    /// the source, so none bears on the verdict.
    pub(crate) added: Vec<AddedConflict>,
    /// The loop's separation certificate's verdict, where it carries one
    /// [PAR-3].
    pub(crate) apart: Option<Apart>,
}

/// Whether two members may be executed overlapped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Verdict {
    Granted,
    /// A pair of accesses is left overlapping: the first refuted pair, or
    /// the first pair where none is refuted.
    NotGranted(Overlapping),
    /// A member has no permission [PAR-1].
    Excluded(Exclusion),
    /// The accesses are apart, and what the permission, or one kept around
    /// it, rests on is derived only with a fact a member before may establish
    /// [PAR-1].
    Rests(Resting),
}

/// What a permission would rest on that the members alone do not derive
/// [PAR-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Resting {
    /// An obligation of a member: where it is owed or written, and what it is.
    Obligation {
        at: NodePath,
        what: Cow<'static, str>,
    },
    /// The separation of two paths an instruction of a member at `at` takes [OWN-7], each as a
    /// rejection spells it.
    Paths {
        at: NodePath,
        first: String,
        second: String,
    },
    /// The separation of the loop `of`'s iterations, or of the statement `of`
    /// from one before it, with the first pair of accesses left overlapping
    /// where they were judged [PAR-1, PAR-2, PAR-3].
    Separation {
        of: NodePath,
        overlapping: Option<Overlapping>,
    },
    /// The members alone could not be judged, for the reason given: a fixed
    /// sentence, which names nothing by an id of this check.
    Unjudged(Cow<'static, str>),
    /// The judgment of the members alone failed, for the reason given.
    Failed(String),
}

/// A pair of accesses of two members that is not disjoint, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Overlapping {
    pub(crate) first: AccessSite,
    pub(crate) second: AccessSite,
    pub(crate) disposition: Disposition,
}

/// One access, by the source node of its instruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AccessSite {
    pub(crate) node: NodePath,
    pub(crate) kind: AccessKind,
}

/// Why a pair of accesses is not disjoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Disposition {
    /// Two places of the accesses meet: at every position the steps are one,
    /// or the derivation proves the condition under which they meet.
    Refuted,
    /// Neither disjointness nor meeting is derived, or a place is not
    /// resolved.
    Open,
    /// The problem is over the named ceiling of the one derivation [DER-2].
    OverCeiling(Ceiling),
}

/// Why a member has no permission [PAR-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Exclusion {
    /// It may wait [WAIT-1].
    MayWait,
    /// The declared boundary of a call in it reaches a one-word cell.
    OneWordCell,
    /// It writes or consumes a place outside the storage it creates whose
    /// type is or holds a handle of a shared object.
    SharedHandle,
    /// A construct in it has an edge that leaves the member other than by
    /// its normal continuation.
    Leaves,
}

/// One accumulated cell [PAR-4].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Cell {
    /// The source node of the first write that accumulates it.
    pub(crate) node: NodePath,
    pub(crate) accumulation: Accumulation,
}

/// How a cell is accumulated.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Accumulation {
    /// By one row of the operation table, by its spelling.
    Row(&'static str),
    /// By one mark, a value that reads no storage.
    Mark(Marked),
}

/// The value a mark writes, compared by value equality [EXEC-1].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Marked {
    /// A constant, whether a literal, a const item or a struct of constants
    /// spells it. It is one value in every function of the inventory.
    Constant(CheckedValue),
    /// Any other value, by its value in the state of its function.
    Value(super::state::values::ValueId),
}

/// A separation certificate's verdict [PAR-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Apart {
    /// The obligation is proved: the certificate holds.
    Holds,
    /// The certificate rejects, at its node, with the first pair of accesses left overlapping in
    /// the order the pairs are judged, refuted or not, and whether any pair is refuted, which the
    /// tests read.
    Rejects {
        at: NodePath,
        overlapping: Overlapping,
        refuted: bool,
    },
    /// The certificate has steps and one of them, or the certificate as a
    /// whole, fails before its target is judged [PRF-1, PRF-2]: the
    /// certificate is rejected.
    Rejected(Rejection),
    /// A fact source of the function could not be formed, so the facts the
    /// judgment read are fewer than the function's: what depends on them is
    /// neither refuted nor proved. The text names the first fact not formed.
    Unproved(String),
    /// The certificate is not judged, for a form the checker cannot judge yet: a compiler
    /// capability gap, never a source verdict.
    Gap(String),
}
