//! Target-independent semantic checking for the active Whitefoot specification.
//!
//! This stage consumes complete lexical resolution and is the sole producer of
//! the private checked-program value that may later authorize lowering. A
//! language feature not implemented yet is reported as an unsupported compiler
//! capability, never as a source-language rejection.

mod active_rules;
mod analysis_form;
mod calls;
mod cell_content;
mod check;
mod constant_conversion;
mod entailment;
mod entry;
mod explanations;
mod goal;
pub(crate) mod kernel;
mod loop_permission;
pub(crate) mod model;
mod obligations;
pub(crate) mod overlap;
pub(crate) mod permission;
mod permission_ledger;
mod place_graph;
mod place_render;
mod places;
#[cfg(test)]
pub(crate) use places::sets::counted;
#[cfg(test)]
pub(crate) use places::UnprovedSeparations;
pub(crate) use places::{
    Places as CheckedPlaces, PlaceMap as CheckedPlaceMap, PlaceRoot as CheckedPlaceRoot, PlaceStep as CheckedResolvedStep,
    ResolvedPlace as CheckedResolvedPlace,
};
mod postcondition;
mod range_facts;
mod range_judgment;
mod storage_depth;
mod tree;

#[cfg(test)]
pub(crate) mod tests;

use crate::{NodePath, ResolutionIssue, SyntaxCoordinate};

pub use check::check_semantics;
#[cfg(test)]
pub(crate) use check::check_semantics_arithmetic_obligations;
#[cfg(test)]
pub(crate) use check::check_semantics_division_obligations;
#[cfg(test)]
pub(crate) use check::{
    contract_questions, draft_decisions, judged_bindings, take_expansion_work, take_reads_met,
};
#[cfg(test)]
pub(crate) use kernel::sources::own::withheld;
pub(crate) use check::{
    ProofReceipts, check_semantics_with_receipts, executable_caller_repair,
    executable_runner_repair, header_invariant_scope_repair,
};
pub(crate) use entry::{EntryRejection, EntryRequest};

/// Each checked function's analysis phase, built again for the rewrites
/// that take it to the run phase.
pub(crate) use analysis_form::{ProgramAnalysis, remove_parameters_of_one_definition};

/// What the analysis phase's build reads beside its function, which a
/// compiler test that visits each built function receives.
#[cfg(test)]
pub(crate) use analysis_form::AnalysisInputs;

/// The table the overlap lowering reads, whichever checker permits.
pub(crate) use overlap::{
    ConditionalCall, FunctionOverlap, IndexedCall, IndexedFamilyKind, IndexedReduction,
    LoopActualization, LoopCombine, LoopOverlap, ProgramOverlap, Site, Split, conditional_call,
};

pub(crate) use model::{
    BindingId, CheckedArrayRoot, CheckedBodyDisposition, CheckedBooleanOperation, CheckedConst,
    CheckedContainerRoot, CheckedConversionMode, CheckedEffectStep, CheckedElement,
    CheckedEnumType, CheckedExpression, CheckedFloatOperation, CheckedFunction,
    CheckedIntegerOperation, CheckedLoopId, CheckedMatchArm, CheckedMatchSelection,
    CheckedMatchType, CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedOwnedTakeCleanup,
    CheckedParameter, CheckedPlaceStep, CheckedProgramData, CheckedProjectedDrop,
    CheckedRangeElementPlace, CheckedRangeSource, CheckedReleaseClass, CheckedSegmentIndex,
    CheckedSegmentSelect, CheckedSegmentSource, CheckedSetTarget, CheckedShared,
    CheckedStateParts, CheckedStatement, CheckedTarget, CheckedTargetDomainObligation, CheckedTargetKind,
    CheckedType, CheckedValue, FunctionId, FunctionMentions, MeasureCell, MeasuredKind,
    NominalId, WindowShape,
};

/// Numbered rule owning one post-resolution semantic rejection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticRule {
    /// Generic numeric identity literal eligibility.
    Form5,
    /// Numeric literal range or canonicality.
    Form7,
    /// Type-driven conditional form, and the `else` spellings it forbids.
    Gram6,
    /// Value-match delivery.
    Give1,
    /// Exact declared-order construction fields.
    Gram8,
    /// Exact declared-order match binders.
    Gram10,
    /// Exact declared-order named user-call arguments.
    Gram11,
    /// Integer-match arm forms and values.
    Gram12,
    /// Composite-type formation and element eligibility.
    Type2,
    /// Cross-module access to a declaration's field [MOD-5].
    Mod5,
    /// A public signature naming an unpublished field [MOD-6].
    Mod6,
    /// Spawns: their position and their callee's conditions.
    Wait3,
    /// Frozen objects: a type argument's parts and consuming uses of a path
    /// through `inner` [SHARE-1].
    Share1,
    /// Atomic statements: the target's type, and a guard or block free of
    /// waiting calls, nested atomic statements and guard writes.
    Share2,
    /// Typed snapshot resource-free owned closure.
    Snap1,
    /// Type invariants: their formation over a struct's own fields and the
    /// publicity of that struct's fields [TYPE-11].
    Type11,
    /// Exact mode/type agreement.
    Type5,
    /// Constructor/variant owner agreement.
    Type6,
    /// The four storage shapes and the cell: constant-capacity placement,
    /// the runtime forms' `Box`-content-only position, and the
    /// refusal of a compiler-owned nominal's constructor `call`.
    /// A reference kind is not a value type: the prelude name `Run`
    /// outside the operand of `&` in a parameter kind [TYPE-8].
    Type8,
    Type9,
    /// Measures and window parts are names, not declarations: a source write
    /// to `len`, `cap`, `head`, `next`, `last`, `filled`, or `free`.
    Type10,
    /// Reaching `Box` content is explicit; a reference is read bare.
    Type7,
    /// Place assignment.
    Set1,
    /// Constant-expression formation and evaluation.
    Const1,
    /// Named-constant type and value formation.
    Const2,
    /// Copy-versus-affine use spelling, the one consuming use, and the death
    /// of the whole binding that rooted a consumed place.
    Own1,
    /// A reference is a local name for a path: the forbidden reference to a
    /// reference variable, the join of a reference variable's path set, and
    /// the static path shape a loop-carried rebinding may not extend.
    Ref1,
    /// Reference validity is a fact: a use of a reference invalidated by a
    /// write, move, or release of a proper prefix, by the end of its root
    /// binding's scope, or by the loss of a payload refinement fact.
    Ref2,
    /// References never escape: assignment into an aggregate, a return, or
    /// capture by a stored function value.
    Ref3,
    /// Range references: formation over an indexable place or another range
    /// reference, re-slicing, and the refusal of a range over a `Ring`.
    Ref4,
    /// Loop-local bindings and the per-iteration liveness agreement read at
    /// the loop head, plus the counted binder's own restrictions.
    Own11,
    /// Join-checked liveness: every predecessor of a join agrees on a
    /// binding's live-or-dead status.
    Liv1,
    /// Linearity read against the scope: the release graph, the `linear`
    /// modifier, the destructuring consume, the partial-consume refusal, and
    /// the linearity bound on a generic parameter.
    Prov6,
    /// There is no take operation and no hole: a move out of a field or of
    /// `Box` content consuming the whole owner, a remaining linear part, a
    /// move out of a window slot or array element, and an assignment over a
    /// linear owned place.
    Win3,
    /// The one heap: total allocation, and the no-heap declaration's refusal
    /// of `Box`, the runtime-capacity shapes, and the allocating rows.
    Stor8,
    /// Operation-table row selection.
    Op1,
    /// Exact integer arithmetic semantics and the constant-operand-class
    /// overflow-obligation discharge.
    Op2,
    /// Subscript base class, bounds-obligation discharge, and offset typing.
    Op4,
    /// Exact `own Bool` explicit-check condition.
    Op5,
    /// Exact conversion-pair result classification.
    Op6,
    /// The window operations: the admitted argument set of the
    /// compiler-owned window parameter, and which boundary each operation
    /// moves.
    Op10,
    /// `swap`: two owned places of one type, neither root consumed, and the
    /// refusal of a `swap` over a copy place.
    Op11,
    /// The atomic in-place update: the target class, the result condition,
    /// and the callee row's refusal to reach a prefix of the target.
    Op12,
    /// `free_empty`: the admitted shape set and the proved-empty obligation.
    Op14,
    /// Function result, reachability, or completion.
    Fn1,
    /// Explicit generic-instantiation argument presence.
    Fn2,
    /// Numeric bounds and named parameter/argument group formation.
    Fn3,
    /// Function-kind signature refinement against the instantiated formal.
    Fn4,
    /// Explicit static member selection from a formal parameter group.
    Fn5,
    /// Structural finiteness of function and nominal instantiation cycles.
    Fn6,
    /// Finite atomic function requirement goal.
    Fn8,
    /// Ordinary coherent held-reference origin and stability contract.
    Hold1,
    /// Verified narrow normal-return relation.
    Fn9,
    /// Guaranteed direct self-tail call and activation replacement.
    Fn10,
    /// A waiting call outside the body of a waiting function.
    Wait1,
    /// Contract vocabulary, the result ordinal, the routes, and where the
    /// relations land.
    Call4,
    /// Effect-row canonicality.
    Eff1,
    /// Exact exhibited-versus-declared effect row.
    Eff2,
    /// The call-site substitution and its pairwise comparison: two
    /// overlapping substituted effects at least one of which writes, the
    /// by-value argument's own contribution, and the outside references the
    /// call invalidates.
    Eff5,
    /// Exhaustive enum matching.
    Err2,
    /// Exact Result propagation and same-error forwarding.
    Err3,
    /// Counted endpoint admission to the closed term-or-constant vocabulary.
    Ent2,
    /// Borrowing a measure without a field declaration.
    Msr1,
    /// One denotation per operand position, keyed on the parameter's mode.
    Msr3,
    /// Publication: where a declared relation is instantiated, where it is
    /// established, and that a published relation set is consistent.
    Call6,
    /// Proof-only loop invariant formation.
    Inv1,
    /// Finite source-written affine proof formation and checking.
    Prf1,
    /// Range clause formation [RANGE-1].
    Range1,
    /// A range fact owed and not established, at a call, a loop entry, a
    /// back edge or an exit, or a range postcondition no exit selects
    /// [RANGE-3].
    Range3,
    /// A `use` step that instantiates no range fact [RANGE-4].
    Range4,
    /// A counted loop's cross-iteration certificate [RANGE-5].
    Range5,
    /// A relation the draft's rules do not form [REL-5]; cited only under
    /// the draft's rules [`crate::RuleSet::Draft`].
    Rel5,
    /// A relation instance owed at a site and not derived [REL-6]; cited
    /// only under the draft's rules [`crate::RuleSet::Draft`].
    Rel6,
    /// An operation whose domain the new checker does not derive [OP-17];
    /// cited only under the draft's rules [`crate::RuleSet::Draft`].
    Op17,
    /// More argument lists at a declaration than the open applications on
    /// the way allow [FN-12]; cited only under the draft's rules
    /// [`crate::RuleSet::Draft`].
    Fn12,
    /// A type that carries a declared invariant on more paths than its limit
    /// allows [INV-2]; cited only under the draft's rules
    /// [`crate::RuleSet::Draft`].
    Inv2,
    /// The spelling of an owned use: `move` exactly where the type lacks copy [OWN-16], which only the draft defines.
    Own16,
    /// Use of a dead binding, or a write below one [OWN-17], which only the draft defines.
    Own17,
    /// Resolution of an operation spelling to a family and a row, by the draft's [OP-7]; the active
    /// OP-7 is another rule, a naming convention that rejects nothing.
    Op7,
    /// A certificate that separates two iterations of a loop [PAR-3], which only the draft defines.
    Par3,
    /// A certificate step that instances a range fact [PRF-2], which only the draft defines.
    Prf2,
    /// The parts a consumption leaves behind [PROV-7], which only the draft defines.
    Prov7,
    /// The old value an assignment over a live place disposes of [WIN-4], which only the draft defines.
    Win4,
    /// Reachable statements, and a body that ends in a return [FN-11], which only the draft defines.
    Fn11,
    /// One mode and type of every delivery of an initializer [GIVE-2], which only the draft defines.
    Give2,
    /// The arms of an integer match as one set [GRAM-14], which only the draft defines.
    Gram14,
    /// What a public signature may name [MOD-14], which only the draft defines.
    Mod14,
    /// The types and operations a heap declaration withdraws [PROG-5], which only the draft defines.
    Prog5,
}

impl SemanticRule {
    /// Returns the exact numbered rule spelling from the active kernel
    /// specification, or, for a rule only the draft's rules cite, from the
    /// draft in `spec/next/`.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::Form5 => "FORM-5",
            Self::Form7 => "FORM-7",
            Self::Gram6 => "GRAM-6",
            Self::Give1 => "GIVE-1",
            Self::Gram8 => "GRAM-8",
            Self::Gram10 => "GRAM-10",
            Self::Gram11 => "GRAM-11",
            Self::Gram12 => "GRAM-12",
            Self::Type2 => "TYPE-2",
            Self::Mod5 => "MOD-5",
            Self::Mod6 => "MOD-6",
            Self::Type5 => "TYPE-5",
            Self::Type6 => "TYPE-6",
            Self::Type8 => "TYPE-8",
            Self::Type9 => "TYPE-9",
            Self::Type10 => "TYPE-10",
            Self::Type11 => "TYPE-11",
            Self::Type7 => "TYPE-7",
            Self::Set1 => "SET-1",
            Self::Const1 => "CONST-1",
            Self::Const2 => "CONST-2",
            Self::Own1 => "OWN-1",
            Self::Ref1 => "REF-1",
            Self::Ref2 => "REF-2",
            Self::Ref3 => "REF-3",
            Self::Ref4 => "REF-4",
            Self::Own11 => "OWN-11",
            Self::Liv1 => "LIV-1",
            Self::Prov6 => "PROV-6",
            Self::Win3 => "WIN-3",
            Self::Stor8 => "STOR-8",
            Self::Op1 => "OP-1",
            Self::Op2 => "OP-2",
            Self::Op4 => "OP-4",
            Self::Op5 => "OP-5",
            Self::Op6 => "OP-6",
            Self::Op10 => "OP-10",
            Self::Op11 => "OP-11",
            Self::Op12 => "OP-12",
            Self::Op14 => "OP-14",
            Self::Fn1 => "FN-1",
            Self::Fn2 => "FN-2",
            Self::Fn3 => "FN-3",
            Self::Fn4 => "FN-4",
            Self::Fn5 => "FN-5",
            Self::Fn6 => "FN-6",
            Self::Fn8 => "FN-8",
            Self::Hold1 => "HOLD-1",
            Self::Fn9 => "FN-9",
            Self::Fn10 => "FN-10",
            Self::Wait1 => "WAIT-1",
            Self::Wait3 => "WAIT-3",
            Self::Share1 => "SHARE-1",
            Self::Share2 => "SHARE-2",
            Self::Snap1 => "SNAP-1",
            Self::Call4 => "CALL-4",
            Self::Eff1 => "EFF-1",
            Self::Eff2 => "EFF-2",
            Self::Eff5 => "EFF-5",
            Self::Err2 => "ERR-2",
            Self::Err3 => "ERR-3",
            Self::Ent2 => "ENT-2",
            Self::Msr1 => "MSR-1",
            Self::Msr3 => "MSR-3",
            Self::Call6 => "CALL-6",
            Self::Inv1 => "INV-1",
            Self::Prf1 => "PRF-1",
            Self::Range1 => "RANGE-1",
            Self::Range3 => "RANGE-3",
            Self::Range4 => "RANGE-4",
            Self::Range5 => "RANGE-5",
            Self::Rel5 => "REL-5",
            Self::Rel6 => "REL-6",
            Self::Op17 => "OP-17",
            Self::Fn12 => "FN-12",
            Self::Inv2 => "INV-2",
            Self::Own16 => "OWN-16",
            Self::Own17 => "OWN-17",
            Self::Op7 => "OP-7",
            Self::Par3 => "PAR-3",
            Self::Prf2 => "PRF-2",
            Self::Prov7 => "PROV-7",
            Self::Win4 => "WIN-4",
            Self::Fn11 => "FN-11",
            Self::Give2 => "GIVE-2",
            Self::Gram14 => "GRAM-14",
            Self::Mod14 => "MOD-14",
            Self::Prog5 => "PROG-5",
        }
    }

    /// The rules only the draft's rules cite: rules of the draft in
    /// `spec/next/` and of no active specification, outside the active
    /// definition order.
    #[cfg(test)]
    pub(crate) const DRAFT_ONLY: [Self; 16] = [
        Self::Op17,
        Self::Rel5,
        Self::Rel6,
        Self::Fn12,
        Self::Inv2,
        Self::Own16,
        Self::Own17,
        Self::Par3,
        Self::Prf2,
        Self::Prov7,
        Self::Win4,
        Self::Fn11,
        Self::Give2,
        Self::Gram14,
        Self::Mod14,
        Self::Prog5,
    ];

    /// The first rule in the active specification's definition order.
    #[cfg(test)]
    pub(crate) const FIRST: Self = Self::Form5;

    /// The rule defined immediately after this one, or `None` for the last.
    ///
    /// This is the enumeration of the semantic rules, and it exists so that a
    /// checked set over them cannot silently omit one. The match is exhaustive,
    /// so a new variant does not compile until it is given a position here and
    /// a rank in [`Self::definition_rank`] — two matches that
    /// `definition_rank_matches_the_active_specification` then checks against
    /// each other, since walking this chain must yield the ranks 0, 1, 2, … in
    /// order. `SemanticRule::Gram6` was omitted from that check's
    /// hand-maintained list until 2026-08-08, which is the omission this makes
    /// impossible rather than merely unlikely.
    #[cfg(test)]
    pub(crate) const fn next_in_definition_order(self) -> Option<Self> {
        Some(match self {
            Self::Form5 => Self::Form7,
            Self::Form7 => Self::Gram6,
            Self::Gram6 => Self::Give1,
            Self::Give1 => Self::Gram8,
            Self::Gram8 => Self::Gram10,
            Self::Gram10 => Self::Gram11,
            Self::Gram11 => Self::Gram12,
            Self::Gram12 => Self::Type2,
            Self::Type2 => Self::Type11,
            Self::Type11 => Self::Type5,
            Self::Type5 => Self::Type6,
            Self::Type6 => Self::Type8,
            Self::Type8 => Self::Type9,
            Self::Type9 => Self::Type10,
            Self::Type10 => Self::Type7,
            Self::Type7 => Self::Set1,
            Self::Set1 => Self::Const1,
            Self::Const1 => Self::Const2,
            Self::Const2 => Self::Own1,
            Self::Own1 => Self::Ref1,
            Self::Ref1 => Self::Ref2,
            Self::Ref2 => Self::Ref3,
            Self::Ref3 => Self::Ref4,
            Self::Ref4 => Self::Own11,
            Self::Own11 => Self::Liv1,
            Self::Liv1 => Self::Prov6,
            Self::Prov6 => Self::Win3,
            Self::Win3 => Self::Stor8,
            Self::Stor8 => Self::Op1,
            Self::Op1 => Self::Op2,
            Self::Op2 => Self::Op4,
            Self::Op4 => Self::Op5,
            Self::Op5 => Self::Op6,
            Self::Op6 => Self::Op10,
            Self::Op10 => Self::Op11,
            Self::Op11 => Self::Op12,
            Self::Op12 => Self::Op14,
            Self::Op14 => Self::Fn1,
            Self::Fn1 => Self::Fn2,
            Self::Fn2 => Self::Fn3,
            Self::Fn3 => Self::Fn4,
            Self::Fn4 => Self::Fn5,
            Self::Fn5 => Self::Fn6,
            Self::Fn6 => Self::Fn8,
            Self::Fn8 => Self::Hold1,
            Self::Hold1 => Self::Fn9,
            Self::Fn9 => Self::Call4,
            Self::Call4 => Self::Fn10,
            Self::Fn10 => Self::Wait1,
            Self::Wait1 => Self::Eff1,
            Self::Eff1 => Self::Eff2,
            Self::Eff2 => Self::Eff5,
            Self::Eff5 => Self::Err2,
            Self::Err2 => Self::Err3,
            Self::Err3 => Self::Mod5,
            Self::Mod5 => Self::Mod6,
            Self::Mod6 => Self::Wait3,
            Self::Wait3 => Self::Share1,
            Self::Share1 => Self::Share2,
            Self::Share2 => Self::Snap1,
            Self::Snap1 => Self::Ent2,
            Self::Ent2 => Self::Msr1,
            Self::Msr1 => Self::Msr3,
            Self::Msr3 => Self::Call6,
            Self::Call6 => Self::Inv1,
            Self::Inv1 => Self::Prf1,
            Self::Prf1 => Self::Range1,
            Self::Range1 => Self::Range3,
            Self::Range3 => Self::Range4,
            Self::Range4 => Self::Range5,
            // The draft-only rules follow no active rule.
            Self::Range5
            | Self::Rel5
            | Self::Rel6
            | Self::Op17
            | Self::Fn12
            | Self::Inv2
            | Self::Own16
            | Self::Own17
            | Self::Op7
            | Self::Par3
            | Self::Prf2
            | Self::Prov7
            | Self::Win4
            | Self::Fn11
            | Self::Give2
            | Self::Gram14
            | Self::Mod14
            | Self::Prog5 => return None,
        })
    }

    /// [DIAG-1] same-node citation rank: this rule's definition position in
    /// the active kernel specification. Simultaneously established
    /// post-resolution rejections whose offending premise is the same use of
    /// the same canonical node are one rejection event citing the established
    /// rule whose rank is least, so a site with a known simultaneity asks its
    /// judgments in ascending rank order. The order is machine-checked
    /// against the active specification text by
    /// `definition_rank_matches_the_active_specification`.
    #[must_use]
    pub const fn definition_rank(self) -> usize {
        match self {
            Self::Form5 => 0,
            Self::Form7 => 1,
            Self::Gram6 => 2,
            Self::Give1 => 3,
            Self::Gram8 => 4,
            Self::Gram10 => 5,
            Self::Gram11 => 6,
            Self::Gram12 => 7,
            Self::Type2 => 8,
            Self::Type11 => 9,
            Self::Type5 => 10,
            Self::Type6 => 11,
            Self::Type8 => 12,
            Self::Type9 => 13,
            Self::Type10 => 14,
            Self::Type7 => 15,
            Self::Set1 => 16,
            Self::Const1 => 17,
            Self::Const2 => 18,
            Self::Own1 => 19,
            Self::Ref1 => 20,
            Self::Ref2 => 21,
            Self::Ref3 => 22,
            Self::Ref4 => 23,
            Self::Own11 => 24,
            Self::Liv1 => 25,
            Self::Prov6 => 26,
            Self::Win3 => 27,
            Self::Stor8 => 28,
            Self::Op1 => 29,
            Self::Op2 => 30,
            Self::Op4 => 31,
            Self::Op5 => 32,
            Self::Op6 => 33,
            Self::Op10 => 34,
            Self::Op11 => 35,
            Self::Op12 => 36,
            Self::Op14 => 37,
            Self::Fn1 => 38,
            Self::Fn2 => 39,
            Self::Fn3 => 40,
            Self::Fn4 => 41,
            Self::Fn5 => 42,
            Self::Fn6 => 43,
            Self::Fn8 => 44,
            Self::Hold1 => 45,
            Self::Fn9 => 46,
            Self::Call4 => 47,
            Self::Fn10 => 48,
            Self::Wait1 => 49,
            Self::Eff1 => 50,
            Self::Eff2 => 51,
            Self::Eff5 => 52,
            Self::Err2 => 53,
            Self::Err3 => 54,
            Self::Mod5 => 55,
            Self::Mod6 => 56,
            Self::Wait3 => 57,
            Self::Share1 => 58,
            Self::Share2 => 59,
            Self::Snap1 => 60,
            Self::Ent2 => 61,
            Self::Msr1 => 62,
            Self::Msr3 => 63,
            Self::Call6 => 64,
            Self::Inv1 => 65,
            Self::Prf1 => 66,
            Self::Range1 => 67,
            Self::Range3 => 68,
            Self::Range4 => 69,
            Self::Range5 => 70,
            // After every active rule, in the draft's order: these are cited
            // only where the draft's rules replace an active outcome, never
            // beside an active rule at one node.
            Self::Op17 => 71,
            Self::Rel5 => 72,
            Self::Rel6 => 73,
            Self::Fn12 => 74,
            Self::Inv2 => 75,
            // These state a condition an active rule states and a check of
            // the active formation finds, so each ranks as that rule does and
            // a tie at one node falls the same way.
            Self::Own16 => 19,
            Self::Own17 => 19,
            Self::Op7 => 29,
            Self::Par3 => 70,
            Self::Prf2 => 69,
            Self::Prov7 => 26,
            Self::Win4 => 27,
            Self::Fn11 => 38,
            Self::Give2 => 3,
            Self::Gram14 => 7,
            Self::Mod14 => 56,
            Self::Prog5 => 28,
        }
    }
}

/// Exact checked location selected for a semantic rejection, or of a node its
/// payload names.
///
/// A payload that names another node, such as the callee requirement an
/// [FN-8] rejection failed, carries it in this form rather than as a bare
/// path, so the node reaches a reader as a source position: the checker holds
/// the tree that resolves the path, and the driver that renders the rejection
/// does not.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticLocation {
    /// One source-backed production node and its rule-selected coordinate.
    SourceNode(NodePath, SyntaxCoordinate),
}

impl SemanticLocation {
    /// Returns the production node's path from the compilation-unit root.
    #[must_use]
    #[cfg(test)]
    pub const fn path(&self) -> &NodePath {
        let Self::SourceNode(path, _) = self;
        path
    }

    /// Returns the rule-selected source coordinate within that node.
    #[must_use]
    pub const fn coordinate(&self) -> SyntaxCoordinate {
        let Self::SourceNode(_, coordinate) = self;
        *coordinate
    }
}

/// One source match that omits declared enum variants [ERR-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NonExhaustiveMatchSite {
    /// The canonical match node and its complete source extent.
    pub location: SemanticLocation,
    /// The enum's source name, rather than a backend instance identity.
    pub enum_name: String,
    /// Declared variants with no written arm, in declaration order.
    pub missing_variants: Vec<String>,
}

/// Whose verdict a check of a unit is [MOD-8].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VerdictScope {
    /// A source bundle's, which is its root module's [PROG-2].
    Bundle,
    /// One module's, on its own records and the interfaces it reads.
    Module(crate::ModuleId),
    /// A program entry's composition, after every selected module's verdict.
    Composition,
}

impl VerdictScope {
    /// The module whose verdict it is; none for a composition, which has every
    /// selected module's.
    pub(crate) const fn module(self) -> Option<crate::ModuleId> {
        match self {
            Self::Bundle => Some(crate::ModuleId::BUNDLE_ROOT),
            Self::Module(module) => Some(module),
            Self::Composition => None,
        }
    }

    /// Whether the checked unit is lowered: a module's own check is not.
    pub(crate) const fn lowers(self) -> bool {
        match self {
            Self::Bundle | Self::Composition => true,
            Self::Module(_) => false,
        }
    }
}

/// One open application on the way to a declaration that too many argument
/// lists reach [FN-12].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpansionApplication {
    /// Its number in the rejection, from 1, which the routes name.
    pub number: u32,
    /// The declaration that writes it.
    pub writer: String,
    /// The declaration it applies.
    pub target: String,
    /// A place that writes it.
    pub at: SemanticLocation,
}

/// Argument lists that arrive at one declaration, each as the numbers of the
/// applications that lead to it, in order [FN-12].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpansionRoutes(pub Vec<Vec<u32>>);

/// One non-discharged static source obligation disposition [ENT-6].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StaticObligationDisposition {
    /// The closed state derives the canonical goal or normalization false.
    Refuted,
    /// The closed state derives neither a successful nor a refuting route.
    Unproved,
}

/// Which INV-1 induction obligation a source loop invariant failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoopInvariantProofObligation {
    /// The invariant did not follow from the loop preheader facts at the first
    /// loop header.
    Base,
    /// Some reachable normal body fallthrough did not preserve the invariant
    /// at the next loop header. A counted loop includes its hidden unit binder
    /// update in this transition.
    Backedge,
}

/// The first failed part of one erased local invariant certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceProofObligation {
    /// Zero-based `use` occurrence in source order.
    Premise(u32),
    /// The written weighted sum plus the fixed direct residual rule did not
    /// establish the invariant target.
    Combination,
    /// AUTO already established the target, so the entire written `use` block
    /// is forbidden redundant proof text in this specification version.
    RedundantUseBlock,
    /// Two normalized `use` relations are identical; one explicitly scaled
    /// use must express their combined contribution.
    RepeatedUse { first: u32, repeated: u32 },
    /// The source list exceeds the fixed structural use capacity.
    UseCapacity { maximum: u32, actual: u32 },
    /// A written proof-domain factor or source-order accumulated certificate
    /// exceeded the admitted i128 arithmetic.
    CertificateArithmeticOverflow,
    /// The accumulated certificate exceeded a fixed affine shape capacity.
    CertificateFormationCapacity,
    /// A nonpositive factor reached the certificate core. Canonical source
    /// checking normally rejects this before entailment.
    InvalidUseFactor { use_index: u32 },
    /// A term multiplicity left the certificate sum with a product of two
    /// values that no admitted exact multiplication in scope equals, so the
    /// sum never reduced to an affine inequality.
    NonlinearCertificateSum,
}

/// One non-discharged [FN-8] ordinary-call goal disposition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallRequirementDisposition {
    /// The entering state derives the goal's exact negative sign.
    Refuted,
    /// The entering state derives neither exact sign.
    Unproved,
}

/// What the one derivation found of a goal it does not derive [DER-1,
/// DER-2], under the draft's rules [`crate::RuleSet::Draft`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DerivedDisposition {
    /// The state with the goal is contradictory.
    Refuted,
    /// Neither the goal nor its negation is derived.
    Unproved,
    /// The problem has more atoms than the derivation's ceiling.
    OverAtoms,
    /// A family of the problem has more instances than the derivation's
    /// ceiling.
    OverInstances,
    /// The rejected form adds no fact the state does not already give
    /// [DER-3], and the repair deletes it.
    Redundant,
}

/// The deterministic [FN-8] ordinary-call rejection payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndischargedCallRequirementDetail {
    /// The resolved concrete, possibly generic, callee instance.
    pub concrete_callee: String,
    /// The callee requirement occurrence's `requires_clause` node and its
    /// complete source extent.
    pub requires_clause: SemanticLocation,
    /// Stable structural rendering of the complete instantiated typed goal.
    pub instantiated_goal: String,
    /// The exact non-discharged disposition.
    pub disposition: CallRequirementDisposition,
    /// The repair [DIAG-1], selected by the disposition and by what the
    /// goal's terms are.
    pub mechanical_fix: String,
}

/// How a written form fails a condition of [REL-5].
pub use kernel::relation::Refusal as RelationRefusal;

/// The place a relation is written in, one row of the place table [REL-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelationPlace {
    /// A `requires` clause.
    Requirement,
    /// An `ensures` clause.
    Postcondition,
    /// A struct's type invariant.
    TypeInvariant,
    /// A loop header's invariant.
    LoopHeaderInvariant,
    /// A local `invariant` statement.
    LocalInvariant,
}

/// One non-discharged [FN-9] relation disposition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PostconditionProofDisposition {
    Refuted,
    Unproved,
}

/// The deterministic [FN-9] selected-return rejection payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndischargedPostconditionDetail {
    /// The concrete, possibly generic, function instance.
    pub concrete_function: String,
    /// The unique postcondition occurrence's block node and its complete
    /// source extent.
    pub postcondition: SemanticLocation,
    /// The fixed relation occurrence ordinal (zero in this version).
    pub conjunct: u32,
    /// Exact admitted selector identity and its complete source extent.
    pub selector: SemanticLocation,
    /// The instantiated normalized relation at the selected exit.
    pub relation: String,
    /// The expanded written clause with the selected return substituted.
    pub clause: String,
    /// The exact non-discharged disposition.
    pub disposition: PostconditionProofDisposition,
    /// The repair [DIAG-1], selected by the disposition.
    pub mechanical_fix: String,
}

/// Structured reason for one semantic rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticIssueKind {
    /// A literal is not the unique in-range FORM-7 spelling.
    InvalidIntegerLiteral,
    /// A float literal is not FORM-5's unique finite canonical spelling.
    InvalidFloatLiteral {
        /// The finite value's unique canonical literal, including its suffix;
        /// absent when the candidate has no finite representable value.
        canonical_spelling: Option<String>,
        /// A source change repairing the rejected literal.
        mechanical_fix: String,
    },
    /// [FORM-7] a text item of a character literal or STRING is not its
    /// value's one spelling, or denotes no Unicode scalar value.
    InvalidTextItem {
        /// What the item fails.
        reason: &'static str,
        /// The repair [DIAG-1], giving the value's one spelling, present
        /// where the item denotes a scalar value.
        mechanical_fix: Option<String>,
    },
    /// [FORM-7] a `u8` character literal whose value is above 0x7F, so it is
    /// not an ASCII character.
    NonAsciiByteCharacter {
        /// The repair [DIAG-1]: the same value as a `u32` character, or,
        /// where it fits, the byte written in decimal.
        mechanical_fix: String,
    },
    /// [CONST-2] a STRING whose UTF-8 encoding is not as many bytes as the
    /// `Array<u8, N>` it defines.
    TextLengthMismatch {
        /// The array's declared length N.
        declared_length: u64,
        /// The STRING's UTF-8 byte length.
        byte_length: u64,
        /// The repair [DIAG-1], stating the byte length.
        mechanical_fix: String,
    },
    /// A named constant value does not exactly inhabit its written type.
    InvalidConstValue,
    /// Code or an annotation of another module selects, constructs or binds
    /// a field its declaring module does not publish or its graph row does
    /// not reach, or constructs a value with a readonly field [MOD-5,
    /// TYPE-2].
    InaccessibleField {
        /// The field's spelling.
        field: String,
        /// What access the module lacks.
        reason: &'static str,
    },
    /// An arm names a variant of an enum its module cannot access [MOD-5].
    InaccessibleVariant {
        /// The variant's spelling.
        variant: String,
        /// What access the module lacks.
        reason: &'static str,
    },
    /// A named const's value depends on itself through the listed consts,
    /// in dependency order [CONST-2].
    ConstantCycle {
        /// The consts on the cycle, beginning at the rejected one.
        cycle: Vec<String>,
    },
    /// A const-expression's compile-time evaluation has no u64 result: the
    /// mathematical result lies outside the domain or the divisor is zero.
    /// This is the const-eval overflow policy's rejection [CONST-1]; it is
    /// never a runtime fallback and never enters EFF-2's effect relation.
    ConstEvalOverflow {
        /// Bare spelling of the rejected const operation.
        operation: &'static str,
    },
    /// A const argument's value lies outside the closed range of its const
    /// parameter's integer type [CONST-1]: at the argument when it is closed,
    /// and at the concrete instance that evaluates it otherwise.
    ConstArgumentOutOfRange {
        /// The const parameter's written integer type.
        parameter_type: String,
        /// The argument's evaluated value.
        value: u64,
    },
    /// A const-expression names a runtime arithmetic mode; const evaluation
    /// has exactly the five bare spellings under the const-eval overflow
    /// policy [CONST-1].
    ConstRuntimeArithmeticMode {
        /// Exact mechanical repair selected by CONST-1.
        mechanical_fix: &'static str,
    },
    /// Two exact modes or types disagree.
    TypeMismatch {
        /// The exact type, mode, or written form the position requires.
        expected: String,
        /// The exact type, mode, or written form found there.
        found: String,
        /// A construct-specific repair when the mismatch identifies one.
        mechanical_fix: Option<String>,
    },
    /// [MSR-1] a derived measure has no declared storage field to borrow.
    BorrowOfDerivedMeasure {
        /// The by-value observation in the source's own path spelling.
        mechanical_fix: String,
    },
    /// [OP-10, OP-14] an operand whose shape is outside the operation's
    /// admitted set.
    UnadmittedOperandShape {
        /// The shapes the operation admits.
        expected: &'static str,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// [FN-4] a supplied function whose signature, row or contract does not
    /// match the formal interface it is bound to.
    BehaviorArgumentMismatch {
        /// The part of the formal interface the supplied function misses.
        expected: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// [FN-4] a supplied function whose contract reads a place that neither
    /// the formal's row nor its contract names.
    UnnamedSuppliedRead {
        /// The place, as the supplied function's clause spells it.
        place: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// [FN-3] an interface application in an argument list whose written
    /// arguments are not, in order, the binders one in-scope introduction of
    /// that interface declares: a literal, a primitive or other concrete
    /// type, or a const generic that no such introduction declares.
    UnforwardedGroupApplication {
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A constant was selected as an assignment target.
    ImmutableSetTarget,
    /// SET-1's closed writability relation did not admit the target root.
    InvalidSetTarget {
        /// Resolved target-root class.
        root_class: String,
        /// Closed set of classes required by SET-1.
        required_classes: &'static str,
        /// A cause-specific repair when the rejected path has one.
        mechanical_fix: Option<String>,
    },
    /// A written reference argument reaches immutable source storage.
    ImmutableWrittenArgument {
        /// The named constant or compiler-updated counted binder.
        binding: String,
        /// Restructuring that gives the callee independently writable storage.
        mechanical_fix: &'static str,
    },
    /// [PROV-6] a value linear in this scope is live on an edge leaving it,
    /// where no compiler-derived release exists to carry it.
    LinearValueNotConsumed {
        /// The binding whose value is linear here.
        binding: String,
        /// The nominal whose `linear` declaration created the obligation.
        obligation: String,
        /// Exact restructuring required by PROV-6.
        mechanical_fix: String,
    },
    /// [PROV-6] a consume through a nodrop owner or leaving a linear part.
    LinearValuePartiallyConsumed {
        /// The declaration or bound that withholds drop.
        obligation: String,
        /// The enclosing type or unselected part the consume would abandon.
        residual: String,
        /// Exact restructuring required by PROV-6.
        mechanical_fix: &'static str,
    },
    /// [PROV-6] an instantiation whose argument's capability class does not
    /// satisfy the parameter's written bound.
    LinearityBoundMismatch {
        /// The bounded parameter's written spelling.
        parameter: String,
        /// The written bound.
        bound: &'static str,
        /// The written argument.
        argument: String,
        /// The argument's actual class.
        actual: &'static str,
    },
    /// [LIV-1] two predecessors of one join disagree about whether a binding
    /// is live there.
    LivenessJoinDisagreement {
        /// The binding whose status the predecessors disagree about.
        binding: String,
        /// The predecessor that reaches the join with the binding live.
        live_predecessor: String,
        /// The predecessor that reaches the join with the binding dead.
        dead_predecessor: String,
        /// Exact restructuring required by LIV-1.
        mechanical_fix: String,
    },
    /// [WIN-3] an assignment over a place whose final selected type is
    /// linear. Assigning over an owned place releases the old value when it
    /// is affine; a linear value has no release, so the write is refused.
    ///
    /// This is the successor of v0.59's `RegionBearingCommitTarget` and
    /// `InvalidReplaceTarget`. Both stated a class demand over the target's
    /// selected type — the first that no commit reinitializes a region, the
    /// second that a `replace` target be region-free affine — and both had
    /// regions and the `replace` statement as their subject.
    LinearAssignmentTarget {
        /// Exact selected type.
        target_type: String,
        /// Exact restructuring required by WIN-3.
        mechanical_fix: &'static str,
    },
    /// [TYPE-9] a placement-restricted type was written outside its home,
    /// or its content was moved out of that home. Runtime-capacity shapes
    /// and `Segments` live in `Box` content; maps live in shared-object state.
    InvalidRestrictedTypePlacement {
        /// The exact placement-restricted type.
        spelling: String,
        /// Exact restructuring required by TYPE-9.
        mechanical_fix: String,
    },
    /// [TYPE-2] a nominal type is among its own owned parts other than
    /// through a `Box`, so its layout would be read from itself. Printed only
    /// under the draft's rules [`crate::RuleSet::Draft`]; the active rules
    /// stop as unsupported there.
    NominalContainsItself {
        /// The nominal types on the cycle in order, beginning at the one that
        /// declares the reported field.
        cycle: Vec<String>,
        /// Exact restructuring required by TYPE-2.
        mechanical_fix: String,
    },
    /// [OP-11] `swap` was written over a copy place. `swap` exists because no
    /// source body can write it without a hole [WIN-3]; a copy place has no
    /// hole to avoid.
    SwapOverCopyPlace {
        /// The exact place type the two arguments select.
        place_type: String,
        /// Exact restructuring required by OP-11.
        mechanical_fix: &'static str,
    },
    /// [STOR-8] a compilation unit carrying the no-heap declaration named
    /// `Box` or a runtime-capacity shape, or called an allocating prelude
    /// row.
    HeapTypeUnderNoHeap {
        /// The written spelling that names heap storage.
        spelling: String,
        /// Exact restructuring required by STOR-8.
        mechanical_fix: &'static str,
    },
    /// [WIN-3] a move out of a window slot or an array element, which has no
    /// take operation and leaves no hole.
    InvalidElementMove {
        /// Exact restructuring required by WIN-3.
        mechanical_fix: &'static str,
    },
    /// [OWN-1] a `move` of a place reached through a `^`, which is not
    /// rooted in a live own-mode binding of this function, so it is not one
    /// of the consumes that rule admits.
    MoveThroughReference {
        /// Exact restructuring required by OWN-1.
        mechanical_fix: &'static str,
    },
    /// [TYPE-10] one of the four window-part spellings was written in a
    /// position the rule refuses: a read, a `borrow_expr` or a write of a
    /// window part of the place it follows.
    ///
    /// x1 narrows this to the parts. The measure spellings are the readonly
    /// fields [PRE-1] declares on the storage shapes, so a write of one is
    /// [`SemanticIssueKind::ReadonlyWriteTarget`], and neither set of
    /// spellings is reserved from a declaration any more: a suffix carries
    /// one of these meanings only where the type of the place it follows
    /// gives it one.
    ReservedPseudoField {
        /// The reserved spelling as it was written.
        spelling: String,
        /// Exact restructuring required by TYPE-10.
        mechanical_fix: &'static str,
    },
    /// [SHARE-1] a frozen content argument owns a mutable shared or host part.
    FrozenForbiddenPart {
        /// First mutable shared or host-handle part, in declaration order.
        part: String,
        /// Repair naming that part.
        mechanical_fix: String,
    },
    /// [SHARE-1] a linear state type has its own handle type as a part.
    SharedStateHoldsOwnHandle {
        /// First such part, in declaration order through handle states.
        part: String,
        /// The handle type the state would hold.
        handle: String,
        /// Repair naming that part.
        mechanical_fix: String,
    },
    /// [SHARE-1] frozen content cannot be moved or consumed.
    FrozenContentConsume {
        /// Read or retain the content instead of consuming it.
        mechanical_fix: &'static str,
    },
    /// [TYPE-2] a readonly path cannot be written.
    ReadonlyWriteTarget {
        /// The readonly field's spelling as the declaration writes it.
        spelling: String,
        /// Exact restructuring required by TYPE-2.
        mechanical_fix: &'static str,
    },
    /// `move` was written for a copy value.
    MoveOfCopy {
        /// The place as written at this use.
        binding: String,
        /// Its instantiated source type.
        ty: String,
        /// Why the written consume is unavailable for this value.
        reason: String,
        /// Exact mechanical repair required by OWN-1.
        mechanical_fix: String,
    },
    /// An affine value was used without its required consuming spelling.
    BareAffineUse {
        /// The place as written at this use.
        binding: String,
        /// Its instantiated source type.
        ty: String,
        /// The first part that makes it non-copy, in declaration order.
        reason: String,
        /// Exact mechanical repair required by OWN-1.
        mechanical_fix: String,
    },
    /// [TYPE-2] a constructor `call` named an opaque struct.
    ContainerConstruction {
        /// The nominal the construct named.
        nominal: String,
        /// The repair [DIAG-1], chosen by where the struct comes from.
        mechanical_fix: String,
    },
    /// [TYPE-2] a destructuring `let_stmt` named an opaque struct.
    OpaqueDestructuring {
        /// The nominal the statement named.
        nominal: String,
        /// The repair [DIAG-1], chosen by the opaque struct and its content.
        mechanical_fix: String,
    },
    /// A binding was used after ownership had already been consumed.
    UseAfterMove {
        /// Exact restructuring required by OWN-1.
        mechanical_fix: &'static str,
    },
    /// [REF-2] a reference was used after the event that invalidated it.
    ///
    /// The five v0.59 loan-conflict payloads this variant supersedes —
    /// `InvalidBorrowLifetime`, `BorrowConflict`, `InvalidChildReborrow`,
    /// `InvalidReborrowPosition` and `AmbiguousResultProvenance` — named a
    /// region, a loan strength, a parent holder and a provenance candidate.
    /// None of the four exists: [REF-1] gives a reference a path and nothing
    /// else, and [REF-2] makes the only reference-use rejection the use of an
    /// invalid one, carrying the invalidating event.
    InvalidReferenceUse {
        /// The reference binding, exactly as the source spells it.
        binder: String,
        /// The invalidating event [REF-2] names.
        event: &'static str,
        /// Exact restructuring required by REF-2.
        mechanical_fix: String,
    },
    /// [REF-1] a new payload selection lacks its current variant fact.
    UnestablishedPayloadVariant {
        /// The enum place whose variant must be established.
        place: String,
        /// The variant selected by the source payload suffix.
        variant: String,
        /// Exact restructuring required by REF-1.
        mechanical_fix: &'static str,
    },
    /// [REF-1] `&p` where `p` is a reference variable, which is not storage
    /// of its own.
    ReferenceToReferenceVariable {
        /// Exact restructuring required by REF-1.
        mechanical_fix: &'static str,
    },
    /// [REF-3] a reference was assigned into an aggregate, returned, or
    /// captured by a stored function value.
    EscapingReference {
        /// Exact restructuring required by REF-3.
        mechanical_fix: &'static str,
    },
    /// [REF-4] a range reference was formed over a `Ring`, whose wrapped
    /// window is two extents while `&[T]` has one `len`.
    RangeOverRing {
        /// Exact restructuring required by REF-4.
        mechanical_fix: &'static str,
    },
    /// [REF-4] a range reference was formed over the keyed entries an entry
    /// binding names, which are entries of a table and no run of storage.
    RangeOverEntries {
        /// Exact restructuring required by REF-4.
        mechanical_fix: &'static str,
    },
    /// [REF-4] a relation writes a range step over a base whose type gives no
    /// range kind.
    RangeStepOverNoRun {
        /// The base's type.
        base: String,
        /// Exact restructuring required by REF-4.
        mechanical_fix: &'static str,
    },
    /// [WIN-3] a move out of a window slot or an array element.
    MoveOutOfSlot {
        /// Exact restructuring required by WIN-3.
        mechanical_fix: &'static str,
    },
    /// A borrow holder was used without the required explicit dereference.
    MissingDereference {
        /// Exact mechanical repair selected by TYPE-7.
        mechanical_fix: String,
    },
    /// [TYPE-7] a range referent was used without an admitted projection.
    RangeReferentUse {
        /// [DIAG-1] alias the reference, borrow an element or borrow a
        /// subrange; in a relation, read an element or the length.
        mechanical_fix: String,
    },
    /// [OWN-11] a loop body left a binding declared outside it in a
    /// different live-or-dead status than the entering edge did, so one
    /// iteration would start in a state the previous one did not leave.
    MoveOuterBindingInLoop {
        /// The outer binding whose status the backedge changed.
        binding: String,
        /// Exact restructuring required by OWN-11.
        mechanical_fix: &'static str,
    },
    /// The selected operation family has no row for the written arguments.
    InvalidOperation {
        /// The operation spelling when a concrete repair is available.
        operation: Option<String>,
        /// The source types of the operands or conversion endpoints.
        operand_types: Option<Vec<String>>,
        /// The source change admitted by this operation's domain.
        mechanical_fix: Option<String>,
    },
    /// [OP-16] equality has no row for this type or one of its parts.
    InvalidEqualityType {
        /// The first non-equality part, in declaration order, and its repair.
        mechanical_fix: String,
    },
    /// A contract predicate is not exactly `own Bool`.
    InvalidPredicateCondition,
    /// [OP-5] the fixed automatic derivation decides an `if` or `value_if`
    /// condition: every fact the selected branch would establish is already
    /// derivable, so the test and its dead branch are a redundant source form.
    RedundantCondition {
        /// The rendered condition.
        residual: String,
        /// The truth the condition is decided to have.
        decided: String,
        /// Whether deleting the test alone repairs it, `redundant`, or not,
        /// `decided` [DIAG-1], which only the draft's rules tell apart.
        disposition: Option<&'static str>,
        /// The source facts of the proofs that decided it.
        facts: Vec<String>,
        /// The repair [DIAG-1]: delete the test and its dead branch.
        mechanical_fix: String,
    },
    /// A conditional was written in a form GRAM-6 does not admit for its
    /// class: a Bool-scrutinee `match`, an empty `else`, or an `else` block
    /// holding exactly one `if`.
    InvalidConditionalForm {
        /// Exact mechanical repair selected by GRAM-6.
        mechanical_fix: &'static str,
    },
    /// A subscript's bounds obligation is not derivable from the closed fact
    /// state at its node [OP-4, ENT-6].
    UndischargedBoundsObligation {
        /// The exact ENT-6 residual rendering: offset atom, ` < `, base
        /// place, `.len`.
        residual: String,
        /// The exact non-discharged disposition [MSR-4].
        disposition: StaticObligationDisposition,
        /// The repair [DIAG-1], selected by the disposition and by what the
        /// residual's terms are.
        mechanical_fix: String,
    },
    /// A release selected the empty-run graph but the current facts do not
    /// prove that the run has no initialized elements [PROV-6, ENT-6].
    UndischargedEmptyRunRelease {
        /// The exact remaining relation, `len_of(P) <= 0_u64`.
        residual: String,
        /// The exact non-discharged disposition [OP-14].
        disposition: StaticObligationDisposition,
        /// The repair [DIAG-1], selected by the disposition.
        mechanical_fix: String,
    },
    /// One proof-required exact integer operation's canonical `.defined`
    /// goal is not derivable from the closed fact state [OP-2, ENT-6].
    UndischargedIntegerDomainObligation {
        /// The exact canonical `.defined` predicate for this occurrence.
        residual: String,
        /// The exact non-discharged disposition.
        disposition: StaticObligationDisposition,
        /// The repair [DIAG-1], selected by the disposition and by what the
        /// goal's terms are.
        mechanical_fix: String,
    },
    /// One exact numeric conversion lacks its OP-6 domain proof.
    UndischargedConversionDomainObligation {
        residual: String,
        disposition: StaticObligationDisposition,
        mechanical_fix: String,
    },
    /// One range-reference formation conjunct — `lo <= hi` or `hi <= x.len`
    /// — lacks a [REF-4] proof.
    UndischargedRangeFormationObligation {
        residual: String,
        disposition: StaticObligationDisposition,
        mechanical_fix: String,
    },
    /// Two compared positions have no source proof of the separation their
    /// family needs [OWN-7, WIN-2]: two index or range steps, an index
    /// beside a range, or either beside a window part, in a call's row
    /// [EFF-5], an exchange [OP-11] or two handle places of one atomic
    /// statement [SHARE-2]. The residual names the exact position family.
    UndischargedCallSeparation {
        residual: String,
        mechanical_fix: String,
    },
    /// Two effects of one call's substituted row lie on overlapping paths
    /// and at least one is a write, with no admitted family able to separate
    /// them [EFF-5].
    OverlappingCallEffects {
        first: String,
        second: String,
        mechanical_fix: &'static str,
    },
    /// The callee's contract reads a place below one reference parameter of
    /// the enclosing function, and the call writes through another, but the
    /// enclosing function's row and contract do not name the read place, so
    /// its callers never compare the two [EFF-5].
    UnpassedContractRead {
        unnamed: String,
        written: String,
        mechanical_fix: &'static str,
    },
    /// The row of the callee of an [OP-12] atomic in-place update reaches a
    /// prefix of the updated place: it writes it, moves out of it, or frees
    /// it, any of which would make the old value's transfer and the result's
    /// commit two observable steps rather than one.
    AtomicUpdateReachesTargetPrefix {
        /// The place being updated, as the caller spells it.
        target: String,
        /// The substituted row path that reaches a prefix of it.
        effect: String,
        mechanical_fix: &'static str,
    },
    /// The complete instantiated requirement at an ordinary call is refuted
    /// or unproved in the caller's pre-transfer state [FN-8].
    UndischargedCallRequirement(Box<UndischargedCallRequirementDetail>),
    /// A counted endpoint produced `own u64` but was not itself one preceding
    /// ENT-2 term or constant.
    InvalidCountedEndpoint {
        /// The exact restructuring required by ENT-2.
        mechanical_fix: &'static str,
    },
    /// An unlabeled continue has no enclosing structural loop target [TYPE-6].
    ContinueOutsideLoop {
        /// The source-level repair for the missing target.
        mechanical_fix: &'static str,
    },
    /// An unlabeled break has no enclosing structural loop target [TYPE-6].
    BreakOutsideLoop {
        /// The source-level repair for the missing target.
        mechanical_fix: &'static str,
    },
    /// A range clause, a `use` step or a cross-iteration certificate outside
    /// its formation rule [RANGE-1, RANGE-4, RANGE-5].
    InvalidRangeClause {
        reason: &'static str,
        mechanical_fix: &'static str,
    },
    /// A range fact owed where it is not established [RANGE-3].
    UndischargedRangeFact {
        /// The owed fact's name.
        fact: String,
        /// Where it is owed: a call, a loop entry or back edge, a return or
        /// a propagated error exit.
        site: &'static str,
        /// The first instance case the fixed derivation did not establish.
        missing: String,
        mechanical_fix: &'static str,
    },
    /// Two iterations of a counted loop whose certificate does not separate
    /// a pair of their accesses [RANGE-5].
    UndischargedApart {
        /// The first access pair left overlapping.
        pair: String,
        /// What the draft's one derivation found of the pair [PAR-3].
        disposition: Option<DerivedDisposition>,
        /// The draft's rules give one only where the pair is refuted.
        mechanical_fix: Option<String>,
    },
    /// A proof reads the binding before its own join [WAIT-3].
    PendingSpawnResult {
        binding: String,
        /// In the draft, cite the statement introducing this binding too.
        declared_at: Option<SemanticLocation>,
        join: SemanticLocation,
        mechanical_fix: &'static str,
    },
    /// A header or local invariant violates INV-1 name or target formation.
    InvalidInvariant {
        reason: &'static str,
        mechanical_fix: &'static str,
    },
    /// A struct's type invariant outside [TYPE-11]'s admission.
    InvalidTypeInvariant {
        /// Which admission condition failed.
        reason: &'static str,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A construction whose field operands do not establish one of its
    /// struct's type invariants [TYPE-11].
    UndischargedTypeInvariant {
        /// The `type_invariant` the construction owes.
        type_invariant: SemanticLocation,
        /// The invariant over the operands, in the constructing body's terms.
        instantiated_goal: String,
        /// Whether the operands refute it or leave it unproved.
        disposition: CallRequirementDisposition,
        /// The repair [DIAG-1].
        mechanical_fix: String,
    },
    /// A relation the draft's rules do not form [REL-5], cited only under
    /// those rules [`crate::RuleSet::Draft`].
    RelationNotFormed {
        /// The place the relation is written in [REL-3].
        place: RelationPlace,
        /// The ordinal of [REL-5]'s condition the form fails.
        condition: u32,
        /// How the form fails it.
        reason: RelationRefusal,
        /// The refused form, as written.
        form: String,
        /// The unavailable binding, its declaration and its executable join [REL-3].
        binding: Option<String>,
        declared_at: Option<SemanticLocation>,
        join: Option<SemanticLocation>,
        /// The repair [DIAG-5]; none for an invariant of too many nodes
        /// ([`RelationRefusal::TooManyNodes`]) that is a truth combination
        /// other than a conjunction.
        mechanical_fix: Option<String>,
    },
    /// An operation's domain [OP-17], a subscript's bounds [OP-4] or a
    /// range formation's conjunct [REF-4] the new checker does not derive,
    /// cited only under the draft's rules [`crate::RuleSet::Draft`].
    UnprovedObligation {
        /// The obligation, spelled.
        obligation: String,
        /// What the derivation found.
        disposition: DerivedDisposition,
        /// The repair [DIAG-5].
        mechanical_fix: String,
    },
    /// The certificate of a local invariant or of a counted loop's separation
    /// the new checker rejects at its steps or as a whole [PRF-1, PRF-2],
    /// cited only under the draft's rules [`crate::RuleSet::Draft`].
    RejectedCertificate {
        /// The step as written; none for the certificate as a whole and for a
        /// step's name [PRF-2].
        step: Option<String>,
        /// The condition that fails.
        condition: String,
        /// The result a step reads before its join, its declaration and the
        /// join, as written [REL-3].
        binding: Option<String>,
        declared_at: Option<String>,
        join: Option<String>,
        /// The goal of the derivation the condition asks for, and what is
        /// left of it; none where the condition derives nothing.
        goal: Option<String>,
        residual: Option<String>,
        /// What that derivation found.
        disposition: Option<DerivedDisposition>,
        /// The repair [DIAG-5].
        mechanical_fix: String,
    },
    /// A relation instance owed at a site and not derived [REL-6], cited
    /// only under the draft's rules [`crate::RuleSet::Draft`].
    UndischargedRelation {
        /// The place the relation is written in [REL-3].
        place: RelationPlace,
        /// The clause that states the relation.
        clause: SemanticLocation,
        /// The instance owed at the site, in the site's terms.
        instance: String,
        /// The instance's first atom not derived.
        atom: String,
        /// Whether the state refutes the atom, leaves it unproved, or is a
        /// problem over a ceiling of the derivation.
        disposition: DerivedDisposition,
        /// The repair [DIAG-5].
        mechanical_fix: String,
    },
    /// A type at a position that owes or gives its invariants [REL-3] carries
    /// a declared invariant on more paths than its limit allows [INV-2], cited
    /// only under the draft's rules [`crate::RuleSet::Draft`].
    CarriedInvariantOverLimit {
        /// The type at the position.
        carrying: String,
        /// The type that declares the invariant, as the instance it is.
        declaring: String,
        /// The declared invariant.
        type_invariant: SemanticLocation,
        /// The first path the carrying type has the invariant on, from a value
        /// of that type to the declaring type's.
        path: String,
        /// The distinct steps on a way from the one type to the other.
        steps: u64,
        /// The most paths allowed, which the invariant is on more than.
        allowed_paths: u64,
        /// The repair [DIAG-5].
        mechanical_fix: String,
    },
    /// A `public` field without `readonly` in a struct that declares a type
    /// invariant, which code outside the module could write [TYPE-11].
    TypeInvariantWritableField {
        /// The field's spelling.
        field: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A well-formed source loop invariant failed one of INV-1's two mandatory
    /// induction judgments in the source fact context.
    UndischargedLoopInvariant {
        /// Source spelling of the invariant name.
        name: String,
        /// The failed induction obligation, selected in proof order.
        obligation: LoopInvariantProofObligation,
        /// Source route and line of the failing incoming edge.
        incoming_edge: String,
        /// The exact source-language relation the failed incoming edge had to
        /// establish. A counted-loop backedge renders the hidden next binder
        /// as `i + 1_u64`; no checker-private term identity is exposed.
        required_relation: String,
        /// The failed judgment's disposition [MSR-4].
        disposition: StaticObligationDisposition,
        /// The repair [DIAG-1], selected by the obligation and disposition.
        mechanical_fix: String,
    },
    /// A well-formed blockless local invariant target is not established by
    /// the specification-defined AUTO family in its entering context.
    UndischargedLocalInvariant {
        /// Source spelling of the invariant name.
        name: String,
        /// The target's disposition [MSR-4].
        disposition: StaticObligationDisposition,
        /// The repair [DIAG-1], selected by the disposition.
        mechanical_fix: String,
    },
    /// A `proof_use` relation or certificate factor violates the closed
    /// PRF-1 source form.
    InvalidSourceProof {
        reason: &'static str,
        mechanical_fix: &'static str,
    },
    /// A well-formed local invariant failed in the source fact context.
    /// Written uses are independent entering-context premises; their explicit
    /// weighted sum may establish a target weakened by the fixed direct rule.
    UndischargedSourceProof {
        name: String,
        obligation: SourceProofObligation,
        mechanical_fix: String,
    },
    /// A return expression disagrees with the written function result.
    ReturnMismatch,
    /// A waiting call outside the body of a waiting function [WAIT-1].
    WaitingCallOutsideWaitingFunction {
        /// The waiting callee as written, or `an atomic statement`, which
        /// counts as a waiting call [SHARE-2].
        callee: String,
        /// Where the call stands: the body of a function that does not wait.
        context: &'static str,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An atomic statement's target is not a place of type `Shared<T>`
    /// [SHARE-2].
    AtomicTargetNotShared {
        /// The target's value, as the reference `&place` forms it.
        found: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An entry binding whose index atom is neither a `&[u8]` range nor a
    /// place of type `KeySet` [SHARE-2].
    TableOffsetNotKey {
        mechanical_fix: &'static str,
    },
    TableEntriesNotBorrowed {
        mechanical_fix: &'static str,
    },
    AtomicKeyNotBytes {
        /// The key's value.
        found: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An entry binding whose index atom reads through the statement's
    /// binding or an earlier entry binding, which the statement reads when
    /// it begins, before it holds the state [SHARE-2].
    AtomicKeyReadsTheState {
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An entry binding the guard and block never use, or a statement whose
    /// guard and block reach nothing of its state through any binding
    /// [SHARE-2].
    AtomicBindingUnused {
        /// The binding's name.
        binding: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A waiting call or an atomic statement inside an atomic statement's
    /// guard or block [SHARE-2].
    WaitInsideAtomic {
        /// Which construct: a waiting call or an atomic statement.
        construct: &'static str,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An atomic statement's guard whose footprint writes a path [SHARE-2].
    AtomicGuardWrites {
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A guard calls a boundary that can reach a one-shot decision cell [SHARE-2].
    AtomicGuardDecisionCell {
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// An atomic statement's guard whose call reads or writes a path with a
    /// self-changing host handle part [SHARE-2, PRE-2].
    AtomicGuardReadsSelfChanging {
        /// The first self-changing part of the path's type, from its name.
        handle: String,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A spawn failed its position or its callee's condition [WAIT-3].
    InvalidSpawn {
        /// The failed condition.
        condition: String,
    },
    /// A call-site tail-transfer guarantee failed its named condition.
    InvalidMusttail {
        /// The condition the marked call must satisfy.
        condition: &'static str,
        /// The offending argument or still-live owner, when applicable.
        subject: Option<String>,
    },
    /// A dependency on a function or nominal cycle supplies an argument
    /// that is neither a same-position, same-kind parameter nor closed [FN-6].
    PolymorphicRecursion {
        /// The function or nominal spellings along the shortest cycle
        /// through this dependency, in edge order, joined by ` -> ` and
        /// closed on the caller.
        cycle: String,
        /// The written argument that contains a caller parameter without
        /// forwarding it unchanged at the same position and kind.
        changed_argument: String,
        /// Required FN-6 restructuring.
        mechanical_fix: &'static str,
    },
    /// From the rejected declaration, more argument lists arrive at
    /// `declaration` than 16 for each open application on the way [FN-12],
    /// cited only under the draft's rules [`crate::RuleSet::Draft`].
    ExpansionBeyondLimit {
        /// The declaration the argument lists arrive at.
        declaration: String,
        /// The number of argument lists it may have.
        allowance: u64,
        /// Every open application on the way, in source order.
        applications: Vec<ExpansionApplication>,
        /// One argument list more than the allowance.
        routes: ExpansionRoutes,
        /// How to bring the lists within the limit.
        mechanical_fix: &'static str,
    },
    /// A statement follows a structurally terminating statement.
    UnreachableStatement,
    /// The function body can reach its closing brace.
    FunctionFallthrough,
    /// A requirement entry uses a construct outside the admitted FN-8 goal subset.
    InvalidRequires,
    /// Structural callable requirement failed with ordinary repair guidance.
    InvalidHeldContract { reason: String, mechanical_fix: String },
    /// A selected snapshot input closure contains a resource vertex.
    SnapshotResource { owned_path: String, mechanical_fix: &'static str },
    /// An ensures selector does not match the concrete result class FN-9 admits.
    InvalidPostconditionSelector {
        /// The admitted result data and routes, and how to remove this clause.
        mechanical_fix: &'static str,
    },
    /// [CALL-4] a route omits its ordinal binder where two or more declared
    /// result ordinals could carry it.
    AmbiguousResultRoute {
        /// The repair [DIAG-1], naming the results that could carry the
        /// route.
        mechanical_fix: String,
    },
    /// A route does not bind exactly one declared field of its variant.
    InvalidPostconditionFields {
        /// Declared field names from which one routed field must be selected.
        required_fields: Vec<String>,
    },
    /// The symbolic result candidate conflicts with a live declaration.
    PostconditionCandidateNotFresh {
        /// Written candidate spelling.
        spelling: String,
        /// Ordered live declaration origins that conflict with the candidate.
        conflicts: Vec<crate::SourceOrigin>,
    },
    /// A later ensures-local declaration attempts to shadow the symbolic result.
    PostconditionLocalShadowsResult {
        /// Written candidate spelling.
        spelling: String,
        /// The admitted selector candidate's exact origin.
        selector: crate::SourceOrigin,
    },
    /// An ensures entry uses a construct outside FN-9's proof-only ANF subset.
    InvalidPostconditionClause,
    /// The alpha-expanded final condition is not one output-bearing L0 relation.
    InvalidPostconditionRelation,
    /// [MSR-3] entry is proof-only and directly names an exclusive formal.
    InvalidEntryFormer {
        /// The restructuring this occurrence needs.
        mechanical_fix: &'static str,
    },
    /// [CALL-6] the relations one contract publishes are contradictory at
    /// their establishment point, so every goal a caller submits would
    /// discharge from that contradiction alone.
    ContradictoryPublishedRelations {
        /// The clauses whose conjunction is unsatisfiable, as written.
        relations: Vec<String>,
        /// The result's variant the clauses are contradictory in, where the
        /// new checker judged the contract and a clause is routed.
        route: Option<String>,
        /// The restructuring this contract needs.
        mechanical_fix: &'static str,
    },
    /// A selected Result exit is not a direct canonical `Ok(value: atom)` or `Err(error: atom)`.
    InvalidPostconditionReturn,
    /// One concrete postcondition has no selected normal exit [FN-9,
    /// RANGE-3].
    NoSelectedNormalExit {
        /// The exact fixed residual FN-9 requires, which RANGE-3 shares.
        residual: &'static str,
        /// The repair [DIAG-1].
        mechanical_fix: &'static str,
    },
    /// A selected normal return's complete instantiated FN-9 relation is
    /// refuted or unproved after entry-image stability and ordinary kills.
    UndischargedPostcondition(Box<UndischargedPostconditionDetail>),
    /// Named user-call arguments differ from the parameter list.
    InvalidNamedArguments {
        /// Callee spelling at the call site.
        callee: String,
        /// Exact declared parameter names in their required order.
        declared_parameters: Vec<String>,
    },
    /// Two fields in one owner-local table have the same label.
    DuplicateFieldLabel {
        /// Repeated field label.
        label: String,
    },
    /// Construction fields differ from the constructor's declared table.
    InvalidConstructionFields {
        /// Constructor named at the failing site.
        constructor: String,
        /// Exact declared field labels in their required order.
        declared_fields: Vec<String>,
    },
    /// Match binders differ from the variant's declared field table.
    InvalidMatchFields {
        /// Variant named by the arm.
        variant: String,
        /// Exact declared field labels in their required order.
        declared_fields: Vec<String>,
    },
    /// A match arm names a variant belonging to a different enum.
    ForeignMatchVariant,
    /// A match omits one or more declared variants.
    NonExhaustiveMatch {
        /// Declared variants with no arm, in declaration order.
        missing_variants: Vec<String>,
        /// Every recorded site in traversal order, including the primary
        /// site, with each canonical source node listed once across instances.
        other_sites: Vec<NonExhaustiveMatchSite>,
    },
    /// An enum selection repeats a declared variant.
    DuplicateMatchVariant {
        /// The repeated variant.
        variant: String,
        /// Remove its repeated arm.
        mechanical_fix: String,
    },
    /// An integer-match arm header fails [GRAM-12].
    InvalidIntegerMatchArm {
        /// The failed header premise.
        reason: String,
        /// An exact source repair.
        mechanical_fix: String,
    },
    /// Two arm spellings select the same mathematical value.
    DuplicateIntegerMatchValue {
        /// The decoded value shared by both arms.
        value: i128,
        /// The earlier arm, in source coordinates.
        earlier: SemanticLocation,
        /// Remove or change the later arm's value.
        mechanical_fix: String,
    },
    /// Integer selection violates [ERR-2]'s complete-domain judgment.
    InvalidIntegerMatchCoverage {
        /// The integer type whose full domain is checked.
        integer_type: String,
        /// The required full-domain arm count, or all Int instances.
        domain: String,
        /// Restore the required fallback shape.
        mechanical_fix: String,
    },
    /// A propagation operand or enclosing result has the wrong Result shape.
    InvalidPropagation {
        /// The enclosing function's declared return type.
        enclosing_return_type: String,
        /// The propagation operand's instantiated type.
        operand_type: String,
        /// Handle the operand under this function's return boundary.
        mechanical_fix: String,
    },
    /// `give` is absent, misplaced, duplicated, or followed by a statement.
    InvalidGive,
    /// [GIVE-1] no arm or branch of a value initializer supplies a value,
    /// including when all branches diverge, so the delivery set is empty.
    EmptyDeliverySet {
        /// The binding no value reaches, as the source spells it.
        binding: String,
        /// The repair [DIAG-1]: the statement form, binding dropped.
        mechanical_fix: String,
    },
    /// The effect row is not a valid exact EFF-1 row.
    InvalidEffectRow {
        /// Which EFF-1 condition this row failed.
        reason: &'static str,
        /// Exact repair required by EFF-1 for that condition.
        mechanical_fix: String,
    },
    /// A row carries an entry that another of its entries covers, such as
    /// `reads(p)` or `writes(p.x)` beside `writes(p)`, or `reads(p.x)` beside
    /// `reads(p)`, which EFF-1 never writes because the covering entry
    /// already states it. EFF-1 names no restructuring for it, so the
    /// rejection carries none.
    SubsumedEffectEntry {
        /// The redundant entry as the row writes it.
        entry: String,
        /// The first entry in written order whose path covers it: a `writes`
        /// entry, or a `reads` entry covering a `reads` entry below it.
        covering: String,
    },
    /// The written effect row differs from syntactically exhibited effects.
    EffectMismatch {
        /// A validated EFF-1/EFF-2 row repair, absent when recursive closure
        /// or the substituted component's call checks refuse the candidate.
        expected_row: Option<String>,
        /// The row the declaration writes, in the same spelling.
        found_row: String,
        /// Canonical entries covering exhibited accesses the declaration
        /// does not cover, retained even when no repair row is validated.
        missing: Vec<String>,
        /// Declared categories and paths the body does not exhibit.
        extra: Vec<String>,
        /// The repair [DIAG-1]: declare the validated component rows.
        /// EFF-2 does not require a repair when no row-only edit is validated.
        mechanical_fix: Option<String>,
    },
}

/// A written-argument count and the noun it agrees with, as `1 written type
/// argument` or `2 written type arguments`.
///
/// A diagnostic a writer reads is prose, and "1 written region arguments" is
/// the kind of sentence that makes a reader doubt the rest of it.
pub(crate) fn written_count(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("{count} written {noun}")
    } else {
        format!("{count} written {noun}s")
    }
}

impl SemanticIssueKind {
    /// An operation-domain rejection without a construct-specific repair.
    pub(crate) fn invalid_operation() -> Self {
        Self::InvalidOperation {
            operation: None,
            operand_types: None,
            mechanical_fix: None,
        }
    }

    /// [FN-9] preserves the selector refusal while explaining its admitted
    /// forms. Wording belongs to the shared repair module.
    pub(crate) const fn invalid_postcondition_selector() -> Self {
        Self::InvalidPostconditionSelector {
            mechanical_fix: check::postcondition_selector_repair(),
        }
    }

    /// One [TYPE-5] disagreement, in the spellings the source uses.
    ///
    /// The rejection published neither side for four blind-writer rounds: a
    /// writer was told two types disagree and had to work out which two. Both
    /// are always in hand at the judgment, so both are published. Where the
    /// disagreement is about the written form rather than two types — a
    /// generic form written with no type arguments, a `move` where a place is
    /// required — each side states that form.
    #[must_use]
    pub(crate) fn type_mismatch(expected: impl Into<String>, found: impl Into<String>) -> Self {
        Self::TypeMismatch {
            expected: expected.into(),
            found: found.into(),
            mechanical_fix: None,
        }
    }
}

/// What the draft's [REL-5] rejection says of a relation that is not formed:
/// its place and the condition it fails. The form is the source the rejection
/// is located at.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Unformed {
    /// The relation's place; none for a contract block that holds no relation.
    pub place: Option<RelationPlace>,
    /// The ordinal of [REL-5]'s condition.
    pub condition: u32,
}

impl Unformed {
    /// The place of a relation whose node, or a node containing it, has this
    /// production [REL-3]: a definition reads the roots a requirement reads.
    pub(crate) const fn place(production: crate::Production) -> Option<RelationPlace> {
        use crate::Production;
        Some(match production {
            Production::RequiresClause | Production::ContractDefine => RelationPlace::Requirement,
            Production::EnsuresClause => RelationPlace::Postcondition,
            Production::HeaderInvariant => RelationPlace::LoopHeaderInvariant,
            Production::InvariantStmt => RelationPlace::LocalInvariant,
            Production::TypeInvariant | Production::StructDecl => RelationPlace::TypeInvariant,
            _ => return None,
        })
    }
}

/// One deterministic post-resolution source-language rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticIssue {
    pub(crate) rule: SemanticRule,
    pub(crate) location: SemanticLocation,
    pub(crate) kind: SemanticIssueKind,
    /// The call that requested the concrete generic instance whose check
    /// produced this rejection, when one did. The location stays at the
    /// template's source, which owns the failure, and this names the
    /// requester [FN-2, MOD-8].
    pub(crate) request: Option<crate::SyntaxCoordinate>,
    /// What [REL-5] says of the relation beside the kind, where the draft
    /// cites it for a kind that does not say so itself.
    pub(crate) unformed: Option<Unformed>,
}

impl SemanticIssue {
    /// Returns the exact numbered rule established by this rejection.
    #[must_use]
    pub const fn rule_id(&self) -> &'static str {
        self.rule.id()
    }

    /// Returns the exact numbered rule established by this issue.
    #[must_use]
    #[cfg(test)]
    pub const fn rule(&self) -> SemanticRule {
        self.rule
    }

    /// Returns the exact DIAG-1 semantic location.
    ///
    /// The driver reads it to quote the offending source line, so a semantic
    /// rejection names a file and a line rather than a `SourceId` and a byte.
    #[must_use]
    pub const fn location(&self) -> &SemanticLocation {
        &self.location
    }

    /// Returns the structured rejection premise.
    #[must_use]
    #[cfg(test)]
    pub const fn kind(&self) -> &SemanticIssueKind {
        &self.kind
    }
}

/// A language family that the current compiler has not implemented yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedSemanticFeature {
    /// Type, const, or region polymorphism.
    Generics,
    /// Nongeneric PRE-1 enum types and constructors outside Bool.
    PreludeNominalValues,
    /// A `borrow_expr` whose root is a place form the checker does not yet
    /// resolve to a [REF-1] path. It names no rule: a reference is a local
    /// name for a path and every admitted root has one, so reaching here is
    /// a checker gap and never a source verdict [OWN-8].
    ReferenceFormation,
    /// Composite types or values outside the implemented nominal-data family.
    CompositeValues,
    /// A recursive nominal layout whose finite representation is not selected.
    RecursiveNominalLayout,
    /// An ownership-state join not yet covered by the selected finite rule.
    OwnershipJoin,
    /// A relation or a route of the draft's rules that the active formation
    /// has no form of.
    RelationForm,
    /// An OP-1 family outside the implemented scalar and nominal-tag families.
    OperationFamily,
    /// A range derivation whose exact arithmetic [RANGE-3] leaves the
    /// checker's 128-bit integers. It names no rule: the specified
    /// arithmetic has no bound, so reaching here is a checker gap.
    RangeArithmetic,
    /// A selected ordinary goal whose site the range walk cannot represent or
    /// reach, or a goal the ordinary judgment left out because a bound that only
    /// the range walk proves guards it. Goals outside RANGE-2's range-term shape
    /// keep their ordinary verdict.
    RangeOrdinaryGoal,
    /// A live operation in the range walk has no operand intervals from the
    /// preceding ordinary judgment [RANGE-2, ENT-3.S7].
    RangeOperationIntervals,
    /// A range judgment that left a fact unproved after a loop header forgot
    /// everything, because the loop nest was deeper, or the header's
    /// written set took more walks to settle, than the checker follows;
    /// RANGE-2 forgets only what the body can write.
    RangeLoopNesting,
    /// A call's retained formal row has an unresolved index capture, or a
    /// query needs a reference frame the range walk cannot version precisely,
    /// or a contract names a position whose value at the call this checker
    /// cannot compare with the one a call inside the body reads.
    RangeCallFootprint,
    /// A page's length in a postcondition has no return-site measure term yet.
    PageLengthPostcondition,
    /// Whether the requirements of a contract are contradictory without its
    /// postconditions [CALL-6]: the clauses the checker reads are contradictory
    /// together, and there is a requirement it does not read.
    ContractConsistency,
    /// A place a call or a reference's preservation compares that the new
    /// checker's state cannot name [EFF-5, OP-11, REF-2]. The rules give every
    /// such place, so reaching here is a checker gap.
    UnresolvedPlace,
    /// Under the draft's rules, a type invariant a function owes [REL-3, INV-2]
    /// that the new checker has no form of yet.
    UnjudgedTypeInvariant,
    /// Under the draft's rules, a contract clause, a definition or an
    /// invariant the new checker has no form of yet, which the function that
    /// states it or rests on it owes.
    UnjudgedClause,
    /// Under the draft's rules, what an operation, a range formation or two
    /// places owe that the new checker cannot judge yet [OP-4, OP-17, REF-4,
    /// EFF-5].
    UnjudgedObligation,
    /// Under the draft's rules, a loop's separation certificate [PAR-3] that
    /// the new checker neither holds nor rejects: a fact or a form of it is one
    /// the checker cannot judge yet.
    UnjudgedSeparationCertificate,
    /// Under the draft's rules, a function supplied for a formal whose
    /// contract, or the formal's, has a clause the new checker cannot form or
    /// judge [FN-4, REL-6].
    UnjudgedBinding,
}

/// Exact source node at which an unimplemented compiler family was required.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticUnsupported {
    pub(crate) feature: UnsupportedSemanticFeature,
    pub(crate) node: SemanticLocation,
}

impl SemanticUnsupported {
    /// Returns the unimplemented semantic family.
    #[must_use]
    #[cfg(test)]
    pub const fn feature(&self) -> UnsupportedSemanticFeature {
        self.feature
    }
}

/// Trusted semantic-checker invariant failure, never a source verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticCompilerFailure {
    /// A generic host boundary needs an ABI this compiler cannot share across
    /// all type arguments. This is a compiler capability stop, not rejection.
    UnsupportedGenericHostAbi,
    /// Canonical production topology had an impossible local shape.
    InvalidCanonicalTree,
    /// A resolved declaration or use record was missing or inconsistent.
    InvalidResolution,
    /// Exact source bytes were not representable by the required semantic form.
    InvalidSourceEncoding,
    /// A dense identity or source-coordinate calculation overflowed.
    CounterOverflow,
    /// A function's obligation records and the entailment engine's judgments
    /// disagreed: a record no judgment answered, with no answered record
    /// undischarged, or a judgment that answered no record. The function is
    /// not accepted (`design/compiler/acceptance-records.md`).
    ObligationContract,
    /// The analysis-phase IR built from a checked function broke an invariant
    /// of its phase: a builder defect, never a source verdict.
    AnalysisForm {
        /// The function instance's dense identity.
        function: u32,
        /// The invariant broken and where.
        violation: crate::ir::IrViolation,
    },
    /// The analysis-phase builder met a checked function it has no encoding
    /// for: a builder defect, never a source verdict.
    AnalysisFormBuild {
        /// The function instance's dense identity.
        function: u32,
    },
    /// The new checker's state of a function did not form: a defect of the
    /// analysis phase or of the state, never a source verdict.
    DraftState {
        /// The function instance's dense identity.
        function: u32,
        /// Why, in the state's words.
        reason: &'static str,
    },
}

impl SemanticCompilerFailure {
    /// The failure of `function`'s state for `why`. It ends the check, so its
    /// words are kept for the rest of the process.
    pub(crate) fn state(function: model::FunctionId, why: kernel::state::StateFailure) -> Self {
        Self::DraftState { function: function.0, reason: why.0.leak() }
    }
}

/// Whole-unit semantic success and its only lowering authority.
///
/// It holds what checking concluded and no syntax: a stage that reads
/// resolution records, such as an entry's composition judgment, reads them
/// from the resolved unit the check was made over.
#[derive(Debug)]
pub struct CheckedProgram {
    pub(crate) data: CheckedProgramData,
}

impl CheckedProgram {
    /// [ENT-4] every judgment in the named functions that succeeded only
    /// because the state it was asked in is contradictory, so that a test can
    /// show a repaired program succeeds where its construct runs [DIAG-1].
    #[cfg(test)]
    pub(crate) fn contradictory_successes(&self, functions: &[String]) -> Vec<String> {
        let mut found = Vec::new();
        for function in self
            .data
            .executable_functions()
            .filter(|function| functions.contains(&function.name))
        {
            let summary = &function.entailment;
            if matches!(
                summary.body_disposition,
                CheckedBodyDisposition::Uninhabited { .. }
            ) {
                found.push(format!("the body of `{}`", function.name));
            }
            for obligation in &summary.obligations {
                if obligation.discharged && obligation.contradictory {
                    found.push(format!(
                        "a {:?} obligation in `{}`",
                        obligation.family, function.name
                    ));
                }
            }
            for call in &summary.call_goals {
                if call.disposition == entailment::CallGoalDisposition::Discharged
                    && call
                        .evidence
                        .contains(&entailment::CallGoalEvidence::AllDerivable)
                {
                    found.push(format!(
                        "the call requirement `{}` in `{}`",
                        call.rendered_goal, function.name
                    ));
                }
            }
        }
        // Under the draft's rules, the goals the new checker proved only in a
        // contradictory state, in the functions it decided.
        for (id, goal) in &self.data.draft_contradictions {
            if let Some(function) = self.data.functions.iter().find(|function| function.id == *id)
                && functions.contains(&function.name)
            {
                found.push(format!("{goal} in `{}`, by the new checker", function.name));
            }
        }
        found
    }

    #[cfg(test)]
    pub(crate) fn element_type(&self, element: CheckedElement) -> Option<CheckedType> {
        self.data.elements.get(element.0 as usize).copied()
    }

    /// Returns the number of checked source functions.
    #[must_use]
    #[cfg(test)]
    pub fn function_count(&self) -> usize {
        self.data
            .executable_functions()
            .filter(|function| function.body.is_some())
            .count()
    }

    /// Returns main's ordinary source spelling when the test declares it.
    #[must_use]
    #[cfg(test)]
    pub fn entry_function_name(&self) -> &str {
        self.data
            .functions
            .iter()
            .find(|function| function.name == "main")
            .map_or("", |function| function.name.as_str())
    }
}

/// Failure-atomic result of target-independent semantic checking.
#[derive(Debug)]
pub enum SemanticOutcome {
    /// Every applicable whole-unit judgment succeeded.
    Complete(Box<CheckedProgram>),
    /// A numbered language rule was violated.
    SourceIssue {
        /// Deterministically selected semantic issue.
        issue: SemanticIssue,
    },
    /// A delayed ensures-entry resolver issue selected only after FN-9 selector admission.
    ResolutionIssue {
        /// The original resolution issue, unchanged in rule, location, and payload.
        issue: ResolutionIssue,
    },
    /// Valid source requires a language family the compiler has not implemented.
    Unsupported {
        /// Exact unimplemented family and source node.
        unsupported: SemanticUnsupported,
    },
    /// Trusted compiler invariants failed.
    CompilerFailure {
        /// Internal failure class.
        failure: SemanticCompilerFailure,
    },
}

enum CheckStop {
    Issue(Box<SemanticIssue>),
    Resolution(Box<ResolutionIssue>),
    Unsupported(SemanticUnsupported),
    Compiler(SemanticCompilerFailure),
    /// A finite loop-header path summary grew. Retry the ordinary typed
    /// walk; no partial checked body or obligations are published.
    ReferenceSummaryChanged,
    /// A throwaway FN-9 selector dependency whose ordinary source premise did
    /// not succeed. It must be consumed inside preflight and never becomes a
    /// source or compiler diagnostic of its own.
    PostconditionPrerequisiteUnavailable,
}

impl CheckStop {
    fn source_issue(issue: SemanticIssue) -> Self {
        Self::Issue(Box::new(issue))
    }
}

impl From<SemanticCompilerFailure> for CheckStop {
    fn from(value: SemanticCompilerFailure) -> Self {
        Self::Compiler(value)
    }
}
