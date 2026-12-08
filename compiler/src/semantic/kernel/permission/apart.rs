//! A counted loop's separation certificate [PAR-3]: the obligation that, for
//! any two distinct values of the binder within its range, each pair of
//! accesses of the two iterations of which one writes is disjoint or a pair
//! of accumulating accesses of one cell whose reads and writes lie in the
//! loop body. A call's accesses are its declared row, and no other
//! function's body bears on the verdict.
//!
//! A certificate with steps is not judged here [PRF-1]. A certificate
//! without steps is posed only where the function has no fact source, since
//! the permission forms its state without them, and asks the one derivation
//! to prove the obligation: proved, it holds; otherwise it rejects, at the
//! certificate, with the first pair of accesses left overlapping in the
//! order the pairs are judged, whose own disposition selects the repair.

use std::collections::HashSet;

use super::super::super::check::repairs::apart_overlap_repair;
use super::super::state::loops::{CountedLoop, no_two_iterations};
use super::super::state::{Point, State, StateFailure};
use super::accumulate::{Met, accumulating};
use super::judge::pairs;
use super::members::Tree;
use super::{AccessSite, Apart, Body, Disposition, Overlapping, Program, Verdict};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRegionId, IrRootId};
use crate::semantic::model::{CheckedLoopId, CheckedNominalKind, CheckedStatement, CheckedType};

/// The verdict of the certificate `region`'s loop carries, if it carries one.
/// `counted` is the loop's two iterations, none where its body runs at most
/// once; a posed certificate on such a loop is a failure.
pub(super) fn judge(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    state: &mut State<'_>,
    (region, id): (IrRegionId, CheckedLoopId),
    counted: Option<&CountedLoop>,
    (points, member, own): (&[Point], &[Met], &HashSet<IrRootId>),
) -> Result<Option<Apart>, StateFailure> {
    let Some(certificate) = body
        .function
        .range_facts
        .loops
        .get(&id)
        .and_then(|range| range.apart.as_ref())
    else {
        return Ok(None);
    };
    // A step names a range requirement or a loop's range invariant, so a
    // certificate with steps reads a fact source too; it waits for the steps'
    // check, which comes first [PRF-1].
    if !certificate.uses.is_empty() {
        return Ok(Some(Apart::NotYetJudgeable));
    }
    if !posed(program, body) {
        return Ok(Some(Apart::NotPosed));
    }
    let Some(counted) = counted else {
        return Err(no_two_iterations(region));
    };
    let tags = accumulating(state, program.constants, &[(points, member)], None)?;
    // The payload is the first pair left overlapping in the order the pairs
    // are judged, refuted or not [PAR-3]; its own disposition selects the
    // repair.
    let judged = pairs(state, tree, counted.entry, Some(counted), own, (member, member), &tags)?;
    let refuted = matches!(
        judged.verdict,
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::Refuted,
            ..
        })
    );
    Ok(Some(match judged.first {
        Some(overlapping) => Apart::Rejects {
            at: certificate.node.clone(),
            overlapping,
            refuted,
        },
        None => Apart::Holds,
    }))
}

/// Whether the function has no fact source, since the permission forms its
/// state without them: no requirement, no type invariant of a parameter's
/// type or a part it owns, no written invariant, and no call of a function
/// that states a postcondition.
fn posed(program: &Program<'_>, body: &Body) -> bool {
    let function = &body.function;
    if !function.requirements.is_empty() || !function.range_facts.requirements.is_empty() {
        return false;
    }
    if function
        .range_facts
        .loops
        .values()
        .any(|range| !range.invariants.is_empty())
        || invariants(function.body.as_deref().unwrap_or_default())
    {
        return false;
    }
    let mut seen = HashSet::new();
    if function
        .parameters
        .iter()
        .any(|parameter| carries_invariant(program, parameter.ty, &mut seen))
    {
        return false;
    }
    let calls_ensuring = body.form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
        matches!(
            instruction,
            IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                if program.boundaries.get(call.callee.0 as usize).is_none_or(|boundary| boundary.postconditions)
        )
    });
    !calls_ensuring
}

/// Whether a statement list writes an invariant: a loop's, or a local one.
fn invariants(statements: &[CheckedStatement]) -> bool {
    statements.iter().any(|statement| match statement {
        CheckedStatement::Proof(_) => true,
        CheckedStatement::Loop { invariants: written, body, .. }
        | CheckedStatement::CountedRange {
            invariants: written,
            body,
            ..
        } => !written.is_empty() || invariants(body),
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            arms.iter().any(|arm| invariants(&arm.body))
        }
        CheckedStatement::Atomic { body, .. } => invariants(body),
        _ => false,
    })
}

/// Whether `ty`, or a part it owns, carries a type invariant [INV-2].
fn carries_invariant(program: &Program<'_>, ty: CheckedType, seen: &mut HashSet<CheckedType>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    let types = program.types;
    match ty {
        CheckedType::Nominal(id) => {
            let Some(nominal) = types.nominals.get(id.0 as usize) else {
                return true;
            };
            if nominal.type_invariant {
                return true;
            }
            match &nominal.kind {
                CheckedNominalKind::Struct { fields } => {
                    fields.iter().any(|field| carries_invariant(program, field.ty, seen))
                }
                CheckedNominalKind::Enum { variants } => variants
                    .iter()
                    .flat_map(|variant| &variant.fields)
                    .any(|field| carries_invariant(program, field.ty, seen)),
                CheckedNominalKind::Box { referent, .. } => carries_invariant(program, *referent, seen),
                CheckedNominalKind::Shared { state, .. } => carries_invariant(program, *state, seen),
                CheckedNominalKind::Opaque => false,
            }
        }
        CheckedType::Array { element, .. }
        | CheckedType::Window { element, .. }
        | CheckedType::Buffer { element }
        | CheckedType::Segments { element }
        | CheckedType::Entries { element } => types
            .elements
            .get(element.0 as usize)
            .is_none_or(|element| carries_invariant(program, *element, seen)),
        _ => false,
    }
}

/// A rejection of a separation certificate as the writer reads it [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Rejection {
    pub(crate) rule: &'static str,
    /// The certificate.
    pub(crate) at: NodePath,
    /// The first pair of accesses left overlapping [PAR-3].
    pub(crate) payload: String,
    /// The one alternative a refuted pair carries: change one of the two
    /// accesses.
    pub(crate) repair: Option<String>,
}

/// The rejection of a certificate that does not hold, each access spelled
/// by `spell` as the writer wrote it.
pub(crate) fn rejection(at: &NodePath, overlapping: &Overlapping, spell: impl Fn(&NodePath) -> String) -> Rejection {
    let access = |site: &AccessSite| {
        let kind = if site.kind.writes() { "write" } else { "read" };
        format!("the {kind} {}", spell(&site.node))
    };
    let (first, second) = (spell(&overlapping.first.node), spell(&overlapping.second.node));
    Rejection {
        rule: "PAR-3",
        at: at.clone(),
        payload: format!(
            "{} and {} of another iteration",
            access(&overlapping.first),
            access(&overlapping.second)
        ),
        repair: (overlapping.disposition == Disposition::Refuted).then(|| apart_overlap_repair(&first, &second)),
    }
}
