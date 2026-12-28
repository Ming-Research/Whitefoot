//! The postconditions a function records: each written clause, by the result
//! its selector binds, and each type invariant its results and written
//! referents carry. What each states is in the unit's contract table.

use crate::{NodePath, ResolvedTarget, SourceOrigin};

use super::model::{CheckedType, FunctionId};

/// One admitted concrete selector and its resolver-owned source identities.
#[allow(dead_code)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedPostconditionSelector {
    pub(crate) function: FunctionId,
    pub(crate) block: NodePath,
    pub(crate) selector: NodePath,
    pub(crate) candidate: SourceOrigin,
    /// The declared result ordinal the clause's route restricts, or a type
    /// invariant is taken over; zero where neither gives one.
    pub(crate) ordinal: u32,
    pub(crate) variant: Option<ResolvedTarget>,
    /// The variant field a routed clause reads: the first a written route
    /// binds, or the one that carries a type invariant [REL-3]. `None` for an
    /// unrouted clause.
    pub(crate) route: Option<PayloadRoute>,
    /// Whether a type invariant generated this clause, rather than
    /// a writer. A generated routed clause that no exit selects holds
    /// vacuously.
    pub(crate) generated: bool,
    /// The type of the ordinal's datum: the declared result type of an
    /// unrouted clause, the routed field's type of a routed one.
    pub(crate) result_type: CheckedType,
}

/// One variant field of an enum, by the declaration-order positions of the
/// variant among its enum's variants and of the field among its fields, and
/// the variant's tag, which an arm names [REL-3].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct PayloadRoute {
    pub(crate) variant: u32,
    pub(crate) field: u32,
    pub(crate) tag: u32,
}

/// [REL-3] one type invariant of the struct a parameter's enum carries in
/// one variant field: a requirement restricted to a value of that parameter
/// holding the variant, over that field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedRoutedRequirement {
    /// The `type_invariant` occurrence.
    pub(crate) clause: NodePath,
    /// The parameter ordinal the requirement is taken over.
    pub(crate) subject: u32,
    pub(crate) route: PayloadRoute,
}

impl CheckedPostconditionSelector {
    /// Whether this clause is routed: written with a variant-field route, or
    /// generated over a variant field.
    pub(crate) const fn is_routed(&self) -> bool {
        self.variant.is_some() || self.route.is_some()
    }

    /// Whether this is a routed clause a type invariant generated,
    /// which holds vacuously where no exit selects it.
    pub(crate) const fn vacuous_when_unselected(&self) -> bool {
        self.generated && self.route.is_some()
    }
}

/// One postcondition a function's exits record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedPostcondition {
    pub(crate) selector: CheckedPostconditionSelector,
    /// [REL-3] the ordinal of the written reference parameter a generated
    /// clause's type invariant is taken over at the exit; `None` where it is
    /// taken over the selector's result, and for a written clause.
    pub(crate) exit_parameter: Option<u32>,
}
