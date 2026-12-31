//! The obligation contract between the structural checker and the kernel's walk
//! (`design/decisions/compiler/checker/acceptance-records.md`).
//!
//! The checker forms one [`ObligationRecord`] for every mandatory obligation of a function it
//! admitted: each partial operation, call requirement, loop invariant, local invariant,
//! postcondition and submitted separation, with the rule an undischarged record is reported under
//! and the node it is judged at. The walk answers each record it judges with one [`RecordAnswer`],
//! and a function is accepted exactly when every record is answered and discharged. A record the
//! walk leaves unanswered therefore rejects, so an obligation that no walk judges is never
//! accepted, and a family is mapped to its rule once, where the record is formed.

use super::SemanticRule;
use super::model::FunctionId;
use super::postcondition::PayloadRoute;
use crate::NodePath;

/// The [DER-1] obligation family one outcome belongs to.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ObligationFamily {
    /// A subscript bounds obligation `i < P.len` [OP-4, WIN-1].
    Bounds,
    /// One canonical `.defined` goal for a proof-required exact integer
    /// operation [OP-17, DER-1].
    IntegerDomain,
    /// One exact numeric conversion's `cvt.defined` domain [OP-17].
    ConversionDomain,
    /// One range-reference formation goal `lo <= hi` or `hi <= x.len`,
    /// submitted under [DER-1] exactly as every other consumer's obligation
    /// is [REF-4].
    RangeFormation,
    /// Two range steps of a compared pair of paths must be disjoint, by the
    /// four non-strict orderings [OWN-7] submits under [DER-1] [EFF-5]. The
    /// number is the query's position in the function's call separations.
    CallSeparation(u32),
    /// Disjoint positions exclude proper ancestry at an exchange [OP-11]. The
    /// number is the query's position in the function's call separations.
    ExchangeSeparation(u32),
    /// Two handle places of one atomic statement, one of a whole target,
    /// must select different storage [SHARE-2, OWN-7]. The number is the
    /// query's position in the function's call separations.
    /// A REF-2 use depends on this event-site separation query.
    ReferencePreservation(u32),
}

/// One mandatory obligation of a checked function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ObligationRecord {
    /// The rule an undischarged record is reported under, and the rank
    /// [DIAG-1] breaks a tie at one position with.
    pub(crate) rule: SemanticRule,
    /// The node the obligation is judged at: a subscript's `psuffix`, an
    /// operation's carrier, a call, a separation or reference-use site, an
    /// invariant, or an ensures selector.
    pub(crate) site: NodePath,
    pub(crate) subject: ObligationSubject,
}

/// What one record asks, and the identity its answer is found by.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ObligationSubject {
    /// [OP-5] the source redundancy of one `if` or `value_if` condition,
    /// recorded at its complete condition `expr`.
    Condition,
    /// One obligation of a fixed family at the site: an [OP-4]
    /// subscript, an [OP-17] exact integer operation or
    /// conversion, one of a [REF-4] formation's two conjuncts, or a
    /// submitted separation [EFF-5, OP-11, REF-2].
    Source {
        family: ObligationFamily,
        conjunct: u8,
    },
    /// One instantiated callee requirement at the call [REL-3].
    CallRequirement {
        callee: FunctionId,
        requires_clause: NodePath,
        /// [REL-3] the requirement's subject ordinal.
        subject: Option<u32>,
        /// [REL-3] the variant field of the subject a routed requirement
        /// is taken over: one type invariant reached through two payloads of
        /// one argument is two requirements.
        route: Option<PayloadRoute>,
    },
    /// One type invariant of the struct a construction forms, owed after its
    /// operands [REL-3].
    Construction { type_invariant: NodePath },
    /// One type invariant of an atomic statement's state, owed at the
    /// record's site: a statement that leaves the block, or the atomic
    /// statement itself where the block falls through [REL-3, SHARE-2].
    /// Each edge owes the statement's one obligation.
    AtomicExit {
        statement: NodePath,
        /// The place, among the statement's targets, of the one whose state
        /// the invariant is of.
        target: u32,
        type_invariant: NodePath,
    },
    /// One source-written loop invariant's induction [REL-3].
    LoopInvariant {
        inputs: Vec<LoopInductionInput>,
    },
    /// One local invariant, derived, or proved by its written certificate
    /// [REL-3, PRF-1].
    SourceProof,
    /// One ensures relation, proved at every selected normal exit [REL-6].
    Postcondition { relation_ordinal: u32 },
}

/// How control reaches the next header of a loop [REL-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LoopInductionRoute {
    Fallthrough,
    Continue { statement: NodePath },
}

/// One edge into the next header of a loop, at which its invariants are
/// owed again [REL-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoopInductionInput {
    pub(crate) site: NodePath,
    pub(crate) branch: String,
    pub(crate) route: LoopInductionRoute,
}
