//! The obligation contract between the structural checker and the entailment
//! engine (`design/compiler/acceptance-records.md`).
//!
//! The checker forms one [`ObligationRecord`] for every mandatory obligation
//! of a function it admitted: each partial operation, call requirement, loop
//! invariant, local invariant, postcondition and submitted separation, with
//! the rule an undischarged record is reported under and the node it is
//! judged at. The engine answers each record it judges with one
//! [`RecordAnswer`], and a function is accepted exactly when every record is
//! answered and discharged. A record the engine leaves unanswered therefore
//! rejects, so an obligation that no walk judges is never accepted, and a
//! family is mapped to its rule once, where the record is formed.

use super::{RelationPlace, SemanticRule};
use super::model::FunctionId;
use super::postcondition::PayloadRoute;
use crate::NodePath;

/// The [ENT-6] obligation family one outcome belongs to.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ObligationFamily {
    /// A subscript bounds obligation `i < P.len` [OP-4, WIN-1].
    Bounds,
    /// One canonical `.defined` goal for a proof-required exact integer
    /// operation [OP-2, ENT-6].
    IntegerDomain,
    /// One exact numeric conversion's `cvt.defined` domain [OP-6].
    ConversionDomain,
    /// One range-reference formation goal `lo <= hi` or `hi <= x.len`,
    /// submitted under [MSR-4] exactly as every other consumer's obligation
    /// is [REF-4].
    RangeFormation,
    /// Two range steps of a compared pair of paths must be disjoint, by the
    /// four non-strict orderings [OWN-7] submits under [ENT-6] [EFF-5]. The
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
    /// The return this record's answer is for, where the obligation is one
    /// read of a postcondition: it is owed at each return that selects the
    /// clause [FN-9], with one record for each.
    pub(crate) exit: Option<NodePath>,
    /// What reads the place or evaluates the operation that owes it.
    pub(crate) owed_in: OwedIn,
}

/// What an obligation belongs to: a construct the body evaluates, or a
/// relation, which evaluates nothing [REL-2] and whose reads are defined in
/// the state its place names [REL-3, REL-4].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum OwedIn {
    Body,
    /// A read of the relation written in `place`, by its clause: a
    /// `requires` clause, an `ensures` block or an invariant. A `define`'s
    /// read is owed in the clause that forms it.
    Relation { place: RelationPlace, clause: NodePath },
    /// A read of a comparison step of a local invariant's certificate
    /// [PRF-1], which is no place of a relation.
    CertificateStep,
}

/// What one record asks, and the identity its answer is found by.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ObligationSubject {
    /// [OP-5] the source redundancy of one `if` or `value_if` condition,
    /// recorded at its complete condition `expr`.
    Condition,
    /// One [ENT-6] obligation of a fixed family at the site: an [OP-4]
    /// subscript, an [OP-2] exact integer operation, an [OP-6] exact
    /// conversion, one of a [REF-4] formation's two conjuncts, or a
    /// submitted separation [EFF-5, OP-11, REF-2].
    Source {
        family: ObligationFamily,
        conjunct: u8,
    },
    /// One instantiated callee requirement at the call [FN-8, OP-14].
    CallRequirement {
        callee: FunctionId,
        requires_clause: NodePath,
        /// [TYPE-11] the requirement's subject ordinal.
        subject: Option<u32>,
        /// [TYPE-11] the variant field of the subject a routed requirement
        /// is taken over: one type invariant reached through two payloads of
        /// one argument is two requirements.
        route: Option<PayloadRoute>,
    },
    /// One type invariant of an atomic statement's state, owed at the
    /// record's site: a statement that leaves the block, or the atomic
    /// statement itself where the block falls through [TYPE-11, SHARE-2].
    /// Each edge owes the statement's one obligation.
    AtomicExit {
        statement: NodePath,
        /// The place, among the statement's targets, of the one whose state
        /// the invariant is of.
        target: u32,
        type_invariant: NodePath,
    },
    /// One source-written loop invariant's induction [INV-1].
    LoopInvariant {
        inputs: Vec<LoopInductionInput>,
    },
    /// One local invariant, proved by AUTO or by its written certificate
    /// [INV-1, PRF-1].
    SourceProof,
    /// One ensures relation, proved at every selected normal exit [FN-9].
    Postcondition { relation_ordinal: u32 },
}

/// How control reaches the next header of a loop [INV-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LoopInductionRoute {
    Fallthrough,
    Continue { statement: NodePath },
}

/// One edge into the next header of a loop, at which its invariants are
/// owed again [INV-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoopInductionInput {
    pub(crate) site: NodePath,
    pub(crate) branch: String,
    pub(crate) route: LoopInductionRoute,
}
