//! A counted loop's separation certificate [PAR-3]: the obligation that, for
//! any two distinct values of the binder within its range, each pair of
//! accesses of the two iterations of which one writes is disjoint or a pair
//! of accumulating accesses of one cell whose reads and writes lie in the
//! loop body. A call's accesses are its declared row, and no other
//! function's body bears on the verdict.
//!
//! A certificate without steps is posed only where the function has no fact
//! source, since the permission forms its state without them, and asks the
//! one derivation to prove the obligation: proved, it holds; otherwise it
//! rejects, at the certificate, with the first pair of accesses left
//! overlapping in the order the pairs are judged, whose own disposition
//! selects the repair.
//!
//! A certificate with steps is judged in a state of its own that the fact
//! sources have been run over, since a step names a range requirement or a
//! loop's range invariant, which are facts of that state [PRF-1]. Its steps
//! are formed with the certificate's two iteration names, each derived in the
//! problem of the two iterations, and then added to the problem of each pair
//! of accesses. Where a source could not form a fact the state holds fewer
//! facts than the function's, so only what no fact decides is a verdict:
//! what a fact could change is unproved.

use std::collections::HashSet;

use super::super::super::check::repairs::apart_overlap_repair;
use super::super::certificate::recording::NotPosed;
use super::super::certificate::rejection::{Condition, Rejection as Prf};
use super::super::certificate::{self, Owed};
use super::super::derive::{self, Shortcuts};
use super::super::sources::derivation::{Derivation as Deriving, Judged, One};
use super::super::sources::{self, Context, Vacuity};
use super::super::state::facts::Fact;
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::{Point, State, StateFailure};
use super::accumulate::{Met, Tags, accumulating};
use super::judge::{Decide, Members, iteration_roots, mets, pairs};
use super::members::Tree;
use super::{AccessSite, Apart, Body, Disposition, Overlapping, Program, Verdict};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRegionId, IrRootId};
use crate::semantic::model::{CheckedLoopId, CheckedNominalKind, CheckedStatement, CheckedType};
use crate::semantic::range_facts::CheckedApart;

/// The counted loop a certificate is written on.
pub(super) struct Loop<'a> {
    pub(super) id: CheckedLoopId,
    pub(super) region: IrRegionId,
    /// The loop's two iterations in the state the permission judged it in.
    pub(super) counted: &'a CountedLoop,
    /// Whether that state freed the loop's binder [PAR-2].
    pub(super) freed: bool,
}

/// The verdict of the certificate the loop `at` carries, if it carries one,
/// over `counted`, the loop's two iterations in `state`.
pub(super) fn judge(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    state: &mut State<'_>,
    at: Loop<'_>,
    (points, member, own): (&[Point], &[Met], &HashSet<IrRootId>),
) -> Result<Option<Apart>, StateFailure> {
    let Loop { id, region, counted, freed } = at;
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
    // certificate with steps reads a fact source: it is judged in a state of
    // its own, and no failure of that state reaches the function's other
    // verdicts. A step is written where the unit's contract table keeps the
    // certificate, whether or not the active checker's instance of the
    // function states anything for it.
    let written = body
        .sourced
        .as_ref()
        .is_some_and(|read| read.contracts.certificate(body.function.id, &certificate.node).is_some());
    if written || !certificate.uses.is_empty() {
        return Ok(Some(stepped(program, body, tree, (region, freed), certificate)));
    }
    if !posed(program, body) {
        return Ok(Some(Apart::NotPosed));
    }
    let tags = accumulating(state, program.constants, &[(points, member)], None)?;
    // The payload is the first pair left overlapping in the order the pairs
    // are judged, refuted or not [PAR-3]; its own disposition selects the
    // repair.
    let judged = pairs(state, tree, counted.entry, Members::Iterations(counted), own, (member, member), (&tags, Decide::Standard))?;
    Ok(Some(match judged.first {
        Some(overlapping) => Apart::Rejects {
            at: certificate.node.clone(),
            overlapping,
            refuted: refuted(&judged.verdict),
        },
        None => Apart::Holds,
    }))
}

/// The verdict of a certificate with steps from the result of judging it in
/// the state of its own: a failure of that state is the certificate's gap and
/// reaches no other verdict of the function.
pub(crate) fn contained(result: Result<Apart, StateFailure>) -> Apart {
    result.unwrap_or_else(|failure| Apart::Gap(failure.0))
}

/// Whether a pair of the verdict is refuted.
fn refuted(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::Refuted,
            ..
        })
    )
}

/// The verdict of a certificate with steps, judged in the state of the fact
/// sources of the function [PRF-1]. A failure of that state is the
/// certificate's gap, and the result is no `Result`, so no failure reaches the
/// function's other verdicts.
fn stepped(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    at: (IrRegionId, bool),
    certificate: &CheckedApart,
) -> Apart {
    contained(attempt(program, body, tree, at, certificate))
}

/// [`stepped`] where a failure of the state of its own is the caller's to
/// contain.
fn attempt(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    (region, freed): (IrRegionId, bool),
    certificate: &CheckedApart,
) -> Result<Apart, StateFailure> {
    let function = &body.function;
    let Some(read) = &body.sourced else {
        return Ok(Apart::Gap("the fact sources of the function were not kept".to_owned()));
    };
    let Some(written) = read.contracts.certificate(function.id, &certificate.node) else {
        return Ok(Apart::Gap("the unit's contract table holds no certificate for it".to_owned()));
    };
    let steps = match read.contracts.steps(function.id, written) {
        Ok(steps) => steps,
        Err(NotPosed::Retired(retired)) => {
            return Ok(Apart::Gap(format!(
                "a step written {retired:?}, which the draft's grammar does not admit"
            )));
        }
    };
    let mut state = State::new(&body.form, function.id, program.callees, program.types)?;
    if freed {
        state.free_binder(region)?;
    }
    let context = Context {
        function,
        contracts: &read.contracts,
        constants: program.constants,
        names: &read.names,
        vacuity: Vacuity::Unasked,
    };
    let (judged, _) = sources::judge_state(&mut state, &context, Shortcuts::On)?;
    let Iterations::Counted(counted) = state.counted_loop(region)? else {
        return Ok(Apart::Gap(
            "the loop has no two iterations in the state of the fact sources".to_owned(),
        ));
    };
    let points = tree.iteration(region);
    let member = mets(&mut state, &points)?;
    let own = iteration_roots(&state, &points);
    let tags = accumulating(&mut state, program.constants, &[(points.as_slice(), member.as_slice())], None)?;
    let mut owed = Separation {
        tree,
        counted: &counted,
        own: &own,
        member: &member,
        tags: &tags,
        node: certificate.node.clone(),
        first: None,
        refuted: false,
    };
    let mut derivation = One::over_iterations(Shortcuts::On, counted.clone());
    let outcome = certificate::judge_owed(
        &mut state,
        &mut derivation,
        counted.entry,
        &mut owed,
        &steps,
        read.names.judged_at_template,
    )?;
    let unformed = judged.unformed.first().map(|unsupported| format!("{unsupported:?}"));
    Ok(settled(outcome, unformed, (&certificate.node, owed.first, owed.refuted)))
}

/// The verdict of a certificate with steps from what the certificates' check
/// found, `unformed` naming the first fact a source could not form. Such a
/// fact leaves the state with fewer facts than the function's: a rejection
/// that no fact can undo stands, and whatever a further fact could change is
/// unproved. `first` and `refuted` are the pair the last derivation left
/// overlapping, with whether any pair is refuted.
pub(crate) fn settled(
    outcome: certificate::Outcome,
    unformed: Option<String>,
    (node, first, refuted): (&NodePath, Option<Overlapping>, bool),
) -> Apart {
    if let Some(unformed) = unformed {
        return match outcome {
            certificate::Outcome::Unsupported(why) => Apart::Gap(why),
            certificate::Outcome::Rejected(rejection) if fact_free(&rejection) => Apart::Rejected(rejection),
            _ => Apart::Unproved(unformed),
        };
    }
    match outcome {
        certificate::Outcome::Holds => Apart::Holds,
        certificate::Outcome::Rejected(rejection) => Apart::Rejected(rejection),
        certificate::Outcome::Unsupported(why) => Apart::Gap(why),
        certificate::Outcome::TargetNotDerived(_) => match first {
            Some(overlapping) => Apart::Rejects {
                at: node.clone(),
                overlapping,
                refuted,
            },
            None => Apart::Gap("the target was not derived and no pair of accesses is left overlapping".to_owned()),
        },
    }
}

/// Whether a rejection holds whatever facts the function states: what a step
/// forms as, its multiplicity, its name's lookups, how many steps there are
/// and whether one repeats another do not read a fact [PRF-1, PRF-2].
fn fact_free(rejection: &Prf) -> bool {
    match rejection {
        Prf::Prf2(_) => true,
        Prf::Prf1(prf1) => matches!(
            prf1.condition,
            Condition::Pending(_)
                | Condition::Formation
                | Condition::Multiplicity { .. }
                | Condition::Count { .. }
                | Condition::Repeated { .. }
        ),
    }
}

/// The obligation of a loop's separation certificate: every pair of the
/// iterations' accesses of which one writes is disjoint [PAR-3].
struct Separation<'a, 'f> {
    tree: &'a Tree<'f>,
    counted: &'a CountedLoop,
    own: &'a HashSet<IrRootId>,
    member: &'a [Met],
    tags: &'a Tags,
    node: NodePath,
    /// The first pair left overlapping by the last derivation.
    first: Option<Overlapping>,
    /// Whether the last derivation left a pair refuted.
    refuted: bool,
}

impl Owed for Separation<'_, '_> {
    fn node(&self) -> NodePath {
        self.node.clone()
    }

    fn spelling(&self) -> String {
        "the separation of the accesses of two iterations".to_owned()
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        _: &mut dyn Deriving,
        _: Point,
    ) -> Result<bool, StateFailure> {
        let judged = pairs(
            state,
            self.tree,
            self.counted.entry,
            Members::Iterations(self.counted),
            self.own,
            (self.member, self.member),
            (self.tags, Decide::Basis),
        )?;
        Ok(judged.first.is_none())
    }

    fn derive(
        &mut self,
        state: &mut State<'_>,
        _: &mut dyn Deriving,
        _: Point,
        added: Vec<Fact>,
    ) -> Result<certificate::Outcome, StateFailure> {
        let judged = pairs(
            state,
            self.tree,
            self.counted.entry,
            Members::Iterations(self.counted),
            self.own,
            (self.member, self.member),
            (self.tags, Decide::WithSteps(&added)),
        )?;
        self.refuted = refuted(&judged.verdict);
        self.first = judged.first;
        Ok(if self.first.is_none() {
            certificate::Outcome::Holds
        } else {
            certificate::Outcome::TargetNotDerived(Judged {
                outcome: derive::Outcome::Open { undecided: Vec::new() },
                residual: Vec::new(),
                endpoint: None,
                conclusion: None,
            })
        })
    }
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
            IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. })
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
                CheckedNominalKind::Box { content, .. } => carries_invariant(program, content.read(), seen),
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
