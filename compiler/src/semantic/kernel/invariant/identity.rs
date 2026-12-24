//! [DIAG-2, INV-2] the identity of a carried obligation: the position its
//! value is owed for at a source node, the path from that value to the part
//! whose type declares the invariant, and the invariant's place among those
//! the type declares. One declared invariant reached through two paths, two
//! invariants on one path and one type at two positions are different
//! obligations of the node.
//!
//! The checker's records and the goals the walk forms with no record take
//! their identity here alike, so a record is answered by the carried
//! invariant of the same identity and by no other.

use crate::NodePath;
use crate::semantic::kernel::relation::Step;
use crate::semantic::kernel::sources::Names;
use crate::semantic::kernel::sources::contracts::ContractTable;
use crate::semantic::kernel::sources::obligations::{ObligationKey, RecordKind, path_text};
use crate::semantic::kernel::state::StateFailure;
use crate::semantic::model::{CheckedFunction, FunctionId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::postcondition::{
    ParameterDenotation, PayloadRoute, PostconditionPlace, PostconditionPlaceRoot, RelationDatum, RelationTemplate,
};

/// The value of a site a carried invariant is owed of [REL-3].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Position {
    /// The argument a call hands its callee's parameter of this ordinal, or
    /// that argument's referent.
    Argument { callee: FunctionId, parameter: u32 },
    /// The function's own result of this ordinal, at an exit.
    Result(u32),
    /// The referent of the function's own parameter of this ordinal, at an
    /// exit.
    Parameter(u32),
    /// The value a formation forms.
    Formed,
    /// The state of an atomic statement's target of this ordinal, at an edge
    /// that leaves its block.
    Target(u32),
}

impl Position {
    /// The kind of record an obligation at this position has.
    pub(crate) const fn kind(self) -> RecordKind {
        match self {
            Self::Argument { .. } => RecordKind::CarriedRequirement,
            Self::Result(_) | Self::Parameter(_) => RecordKind::CarriedPostcondition,
            Self::Formed => RecordKind::Construction,
            Self::Target(_) => RecordKind::AtomicExit,
        }
    }
}

/// One carried obligation of a source node.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct CarriedIdentity {
    pub(crate) position: Position,
    pub(crate) path: Vec<Step>,
    /// The invariant's place among those its type declares.
    pub(crate) ordinal: u32,
}

impl CarriedIdentity {
    /// The key of this obligation of `node` in the draft's ledger: the
    /// position and the path in its role, the ordinal its number.
    pub(crate) fn key(&self, names: &Names, node: &NodePath) -> Result<ObligationKey, StateFailure> {
        let path = path_spelling(&self.path);
        let role = match self.position {
            Position::Argument { callee, parameter } => {
                let callee = names
                    .functions
                    .get(&callee)
                    .ok_or_else(|| StateFailure(format!("function {} has no name", callee.0)))?;
                format!("carried-requires:{callee}:{parameter}:{path}")
            }
            Position::Result(ordinal) => format!("carried-ensures:result:{ordinal}:{path}"),
            Position::Parameter(ordinal) => format!("carried-ensures:parameter:{ordinal}:{path}"),
            Position::Formed => format!("carried-formation:{path}"),
            Position::Target(ordinal) => format!("carried-atomic:{ordinal}:{path}"),
        };
        Ok(ObligationKey {
            module: names.module.clone(),
            function: names.function.clone(),
            node: path_text(node),
            role,
            n: self.ordinal,
        })
    }

    /// The node the obligation is known by, where the position gives it: an
    /// exit's obligation is one of the function's, known by the result or the
    /// parameter in its signature and owed again at each exit.
    pub(crate) fn declared_node<'f>(&self, function: &'f CheckedFunction) -> Option<&'f NodePath> {
        match self.position {
            Position::Result(ordinal) => function.result_nodes.get(ordinal as usize),
            Position::Parameter(ordinal) => function
                .parameters
                .get(ordinal as usize)
                .map(|parameter| &parameter.node_path),
            Position::Argument { .. } | Position::Formed | Position::Target(_) => None,
        }
    }
}

/// A path as a key writes it, `-` where it is empty: `f0` for a field, `v1.0`
/// for a payload field of the variant whose number is 1, `i` for a subscript.
fn path_spelling(path: &[Step]) -> String {
    if path.is_empty() {
        return "-".to_owned();
    }
    path.iter()
        .map(|step| match step {
            Step::Field(field) => format!("f{field}"),
            Step::Payload { variant, field } => format!("v{variant}.{field}"),
            Step::Index(_) => "i".to_owned(),
            // INV-2's paths have no other step.
            Step::Referent | Step::Pages | Step::Measure(_) | Step::Tag | Step::WholeSelection => format!("{step:?}"),
        })
        .collect::<Vec<_>>()
        .join("/")
}

/// The path a routed record reaches its invariant through.
fn routed(route: Option<PayloadRoute>) -> Vec<Step> {
    route
        .map(|route| Step::Payload {
            variant: route.tag,
            field: route.field,
        })
        .into_iter()
        .collect()
}

/// The ordinal of the reference parameter a generated postcondition reads
/// the exit version of, where it reads one rather than a result.
fn exit_parameter(relation: &RelationTemplate) -> Option<u32> {
    relation.operands.iter().flat_map(|term| term.datums()).find_map(|datum| match datum {
        RelationDatum::Parameter {
            ordinal,
            denotation: ParameterDenotation::ExitState,
            ..
        }
        | RelationDatum::Measure(
            _,
            PostconditionPlace {
                root: PostconditionPlaceRoot::ExitParameter { ordinal },
                ..
            },
        ) => Some(*ordinal),
        _ => None,
    })
}

/// The declaration of the type invariant `record` is of, where it is of one.
pub(super) fn clause_of<'f>(function: &'f CheckedFunction, record: &'f ObligationRecord) -> Option<&'f NodePath> {
    match &record.subject {
        ObligationSubject::CallRequirement { requires_clause, .. } => Some(requires_clause),
        ObligationSubject::AtomicExit { type_invariant, .. } => Some(type_invariant),
        ObligationSubject::Postcondition { relation_ordinal } => {
            Some(&function.postconditions.get(*relation_ordinal as usize)?.selector.block)
        }
        _ => None,
    }
}

/// The identity of `record`, one the active checker forms for a type's
/// invariant, with the node it is an obligation of; `None` for any other
/// record, and for one whose invariant `contracts` does not hold.
pub(crate) fn of_record(
    function: &CheckedFunction,
    contracts: &ContractTable,
    record: &ObligationRecord,
) -> Option<(NodePath, CarriedIdentity)> {
    let (position, path, clause, node) = match &record.subject {
        ObligationSubject::CallRequirement {
            callee,
            requires_clause,
            subject: Some(parameter),
            route,
        } => (
            Position::Argument {
                callee: *callee,
                parameter: *parameter,
            },
            routed(*route),
            requires_clause,
            Some(&record.site),
        ),
        // [TYPE-11] a construction owes its own function its invariants.
        ObligationSubject::CallRequirement {
            callee,
            requires_clause,
            subject: None,
            ..
        } if *callee == function.id => (Position::Formed, Vec::new(), requires_clause, Some(&record.site)),
        ObligationSubject::AtomicExit {
            statement,
            target,
            type_invariant,
        } => (Position::Target(*target), Vec::new(), type_invariant, Some(statement)),
        ObligationSubject::Postcondition { relation_ordinal } => {
            let postcondition = function.postconditions.get(*relation_ordinal as usize)?;
            let selector = &postcondition.selector;
            if !selector.generated {
                return None;
            }
            let position = exit_parameter(&postcondition.relation)
                .map_or(Position::Result(selector.ordinal), Position::Parameter);
            (position, routed(selector.route), &selector.block, None)
        }
        ObligationSubject::CallRequirement { .. }
        | ObligationSubject::Condition
        | ObligationSubject::Source { .. }
        | ObligationSubject::LoopInvariant { .. }
        | ObligationSubject::SourceProof => return None,
    };
    let identity = CarriedIdentity {
        position,
        path,
        ordinal: contracts.invariant_ordinal(clause)?,
    };
    let node = node.or_else(|| identity.declared_node(function))?.clone();
    Some((node, identity))
}
