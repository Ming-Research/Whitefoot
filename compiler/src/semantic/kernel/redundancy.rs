//! The redundancy judgments of the checker [OP-5, PRF-1, EFF-1, EFF-2]: a branch condition is
//! rejected when its basis [DER-3] decides it, as redundant where deleting its test alone does what
//! the program did and as decided where it does not. A certificate's redundancy is the certificate
//! check's judgment ([`super::certificate`]), made in PRF-1's order, and an effect-row entry's,
//! covered by another entry or exhibited by no access, the structural checker's; this module only
//! turns each into the same deletion.
//!
//! Each such form is one [`Redundant`] with a [`Repair`]: the one structured
//! deletion the request that deletes redundant source carries out [DIAG-3],
//! the statements the deletion leaves unreachable [FN-11], which the
//! repair's words direct deleting too and the request lists for a person,
//! and whether the deletion loses a call or delays a release or a join, which
//! makes a condition decided. Whether the kept branch leaves a form its
//! binding can take, and whether a name it declares competes where its
//! statements would stand, is read off the source
//! ([`crate::syntax::kept_branch`]). The fact sources' walk judges a
//! condition ([`super::sources::DecidedCondition`]); this module gives its
//! repair.

use std::collections::BTreeSet;

#[cfg(test)]
use super::certificate::Outcome as Certificate;
#[cfg(test)]
use super::certificate::rejection::{Condition as CertificateCondition, Prf1, Rejection};
use super::state::{Point, State, StateFailure, successors};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrEnumType, IrFunction, IrInstruction, IrProof, IrRegion,
    IrRegionKind, IrTerminator, IrValueId,
};
use crate::semantic::model::CheckedFunction;
use crate::semantic::obligations::ObligationSubject;
use crate::syntax::kept_branch::Left;

#[cfg(test)]
/// Which instance of its declaration a body is [FN-2, OP-5].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Instance {
    /// A nongeneric body, judged at its own instance.
    Own,
    /// A generic body at the symbolic instance of its own parameters.
    Symbolic,
    /// A concrete instance of a generic body, which the symbolic instance
    /// judges.
    Concrete,
}

#[cfg(test)]
/// Why a redundancy judgment was not posed.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum NotPosed {
    /// A concrete instance of a generic body.
    ConcreteInstance,
    /// No certificate target over values: relation formation formed no
    /// plain relation, or the state names no value for one of its reads.
    NoTarget,
    /// A certificate the certificate check rejects at a condition PRF-1
    /// names before its redundancy: a step's formation or multiplicity, or
    /// a named step's lookups [PRF-2].
    EarlierRejection,
    /// A condition the walk left unanswered, or a certificate whose check stopped, at a capability
    /// gap of the checker, before it judged the redundancy.
    Unsupported,
}

#[cfg(test)]
/// A judgment, or why it was not posed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Posed<T> {
    Judged(T),
    NotPosed(NotPosed),
}

/// One branch condition of a body: its two-way match and its link.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Condition {
    /// The function's record of the condition.
    pub(crate) record: u32,
    /// The condition's expression, where [OP-5] rejects.
    pub(crate) site: NodePath,
    /// The block whose match the condition ends.
    pub(crate) block: IrBlockId,
    /// The value the match tests.
    pub(crate) scrutinee: IrValueId,
    /// The link: the `if` statement or value `if` the condition opens.
    pub(crate) link: NodePath,
    /// Whether the link is the first link of a value `if` chain, which binds
    /// its delivery [GIVE-1]; a later link of a value chain belongs to the
    /// chain [GRAM-7] and is deleted as a statement chain's later link is.
    pub(crate) value: bool,
    /// The region of the link.
    region: usize,
}

/// What a redundant form is decided to be.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Decided {
    /// A condition decided to this truth.
    #[cfg(test)]
    Truth(bool),
    /// A certificate's target, which its basis decides in the entering
    /// state.
    #[cfg(test)]
    Target,
    /// An effect-row entry, covered by the named entry or exhibited by no
    /// access.
    Entry { covering: Option<String> },
}

/// One rejection whose disposition is redundant or decided [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Redundant<S> {
    pub(crate) rule: &'static str,
    pub(crate) site: S,
    pub(crate) decided: Decided,
    /// The facts that decide a condition, spelled as source [OP-5]; empty
    /// where the types' ranges alone decide it, for a certificate, whose
    /// payload names its target and disposition instead [PRF-1], and for an
    /// effect-row entry.
    pub(crate) deciding_facts: Vec<String>,
    pub(crate) repair: Repair<S>,
}

/// A repair that deletes source and adds none [DIAG-1, DIAG-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Repair<S> {
    pub(crate) deletion: Deletion<S>,
    /// The statements the deletion leaves unreachable [FN-11], in source
    /// order: the repair's words direct deleting them, and the request lists
    /// them and deletes none.
    pub(crate) then_unreachable: Vec<S>,
    /// Everything the deletion would lose or delay, in the order the repair's
    /// steps make up for it. Where there is any, the condition is decided and
    /// not redundant [OP-5]: the request carries nothing out and lists the
    /// test.
    pub(crate) changes: Vec<Change>,
    /// Whether the condition stands in a function that starts a call under a
    /// binding, where deleting one test can make another decided: two tests
    /// may each keep a strand's join in place only while the other stands. A
    /// round carries out one such deletion [DIAG-3].
    pub(crate) one_a_round: bool,
}

/// What deleting a decided test alone would change in what the program does
/// [OP-5].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Change {
    /// The condition calls a function, whose effects, waits and published
    /// facts go with the test.
    LostCall,
    /// Delays a release or a join at the kept branch's end:
    /// a release that does work, or the join of a strand the kept branch's
    /// block started, which that block makes at its end or on delivery.
    BlockEnd,
    /// Delays the join of a strand started before the statement that holds the
    /// test.
    EarlierJoin,
}

/// The one deletion a redundant rejection's repair makes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Deletion<S> {
    /// Deletes the test of an `if` link, or of a later link of a value `if`
    /// chain, and its dead branch, keeping the branch `keep` selects. A
    /// first link is replaced by the kept statements, or by the chain's next
    /// link; a later link decided true becomes its chain's final `else` with
    /// its branch, and one decided false leaves the chain.
    RemoveTest { link: S, keep: bool },
    /// Deletes the test of a value `if` chain's first link and its dead
    /// branch: the kept branch's statements before its delivery go before
    /// the binding, which takes the delivered datum [GIVE-1].
    ResolveValueIf { link: S, keep: bool },
    /// Deletes the steps of a certificate [PRF-1]: of a local invariant, with
    /// their braces, or of an `apart` clause, which keeps its own.
    RemoveUseBlock { target: S },
    /// Deletes an entry of a definition's effect row, and the same entry of
    /// the row of the declaration that corresponds to it [EFF-1, EFF-2,
    /// MOD-7].
    RemoveRowEntry { entry: S },
}

impl<S> Repair<S> {
    /// Whether the condition it repairs is decided and not redundant [OP-5]:
    /// deleting its test alone would change what the program does, or would
    /// leave of the kept branch, as `left` says, no admitted form.
    pub(crate) fn is_decided(&self, left: &Left) -> bool {
        !self.changes.is_empty() || left.several || !left.competing.is_empty()
    }

    /// The same repair at other sites.
    pub(crate) fn map<T>(self, mut site: impl FnMut(S) -> T) -> Repair<T> {
        Repair {
            deletion: match self.deletion {
                Deletion::RemoveTest { link, keep } => Deletion::RemoveTest {
                    link: site(link),
                    keep,
                },
                Deletion::ResolveValueIf { link, keep } => Deletion::ResolveValueIf {
                    link: site(link),
                    keep,
                },
                Deletion::RemoveUseBlock { target } => Deletion::RemoveUseBlock {
                    target: site(target),
                },
                Deletion::RemoveRowEntry { entry } => {
                    Deletion::RemoveRowEntry { entry: site(entry) }
                }
            },
            then_unreachable: self.then_unreachable.into_iter().map(site).collect(),
            changes: self.changes,
            one_a_round: self.one_a_round,
        }
    }
}

/// Every branch condition [OP-5] of `form`, the analysis phase of
/// `function`, in block order: each two-way `Bool` match whose block owes
/// the condition's [OP-5] record, with the link its arms belong to.
pub(crate) fn conditions(form: &IrFunction, function: &CheckedFunction) -> Vec<Condition> {
    let mut found = Vec::new();
    for (block, body) in form.blocks.iter().enumerate() {
        let IrTerminator::Match {
            enum_type: IrEnumType::Bool,
            scrutinee,
            targets,
            ..
        } = &body.terminator
        else {
            continue;
        };
        let Some((record, site)) =
            body.instructions
                .iter()
                .rev()
                .find_map(|instruction| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Proof(
                        IrProof::Obligation { record },
                    )) => function
                        .obligations
                        .get(*record as usize)
                        .filter(|owed| owed.subject == ObligationSubject::Condition)
                        .map(|owed| (*record, owed.site.clone())),
                    _ => None,
                })
        else {
            continue;
        };
        let Some(region) = targets.iter().find_map(|target| {
            arm(form, target.block).and_then(|arm| {
                form.analysis.regions[arm]
                    .parent
                    .map(|parent| parent.index())
            })
        }) else {
            continue;
        };
        let link = &form.analysis.regions[region];
        let Some(node) = link.node else {
            continue;
        };
        found.push(Condition {
            record,
            site,
            block: IrBlockId(u32::try_from(block).unwrap_or(u32::MAX)),
            scrutinee: *scrutinee,
            link: form.analysis.nodes[node.index()].clone(),
            value: matches!(link.kind, IrRegionKind::Initializer(_)),
            region,
        });
    }
    found
}

/// The arm region a branch edge to `block` enters.
fn arm(form: &IrFunction, block: IrBlockId) -> Option<usize> {
    form.analysis
        .regions
        .iter()
        .position(|region| region.kind == IrRegionKind::Arm && region.entry == block)
}

/// [OP-5] the repair of the condition `at`, which the basis decides to
/// `truth`: the deletion of its test and its dead branch, and what that
/// deletion alone would change.
pub(crate) fn repair(
    state: &mut State<'_>,
    form: &IrFunction,
    function: &CheckedFunction,
    at: &Condition,
    truth: bool,
) -> Result<Repair<NodePath>, StateFailure> {
    let (link, keep) = (at.link.clone(), truth);
    Ok(Repair {
        deletion: if at.value {
            Deletion::ResolveValueIf { link, keep }
        } else {
            Deletion::RemoveTest { link, keep }
        },
        then_unreachable: then_unreachable(form, at, keep),
        changes: changes(state, form, function, at, keep)?,
        one_a_round: !function.waiting.context_awaits.is_empty(),
    })
}

#[cfg(test)]
/// [PRF-1] the redundancy of the certificate of the local invariant at `invariant`, read from the
/// certificate check's `verdict`, which judges it in PRF-1's order: a redundant rejection deletes
/// the certificate; a rejection at a condition the order names first
/// or a stop as unsupported before it leaves it unjudged; and any other
/// verdict comes after it and admits the certificate. Not a second judgment.
pub(crate) fn certificate(
    invariant: &NodePath,
    verdict: &Certificate,
) -> Posed<Option<Redundant<NodePath>>> {
    match verdict {
        Certificate::Rejected(Rejection::Prf1(Prf1 {
            condition: CertificateCondition::Redundant,
            ..
        })) => Posed::Judged(Some(Redundant {
            rule: "PRF-1",
            site: invariant.clone(),
            decided: Decided::Target,
            deciding_facts: Vec::new(),
            repair: steps_deletion(invariant.clone()),
        })),
        Certificate::Rejected(
            Rejection::Prf1(Prf1 {
                condition:
                    CertificateCondition::Formation | CertificateCondition::Multiplicity { .. },
                ..
            })
            | Rejection::Prf2(_),
        ) => Posed::NotPosed(NotPosed::EarlierRejection),
        Certificate::Unsupported { stage, .. } if !stage.follows_redundancy() => {
            Posed::NotPosed(NotPosed::Unsupported)
        }
        Certificate::Unsupported { .. }
        | Certificate::Holds
        | Certificate::TargetNotDerived(_)
        | Certificate::Rejected(Rejection::Prf1(_)) => Posed::Judged(None),
    }
}

/// [PRF-1] the repair of a redundant certificate: the deletion of its steps.
pub(crate) fn steps_deletion<S>(target: S) -> Repair<S> {
    Repair {
        deletion: Deletion::RemoveUseBlock { target },
        then_unreachable: Vec::new(),
        changes: Vec::new(),
        one_a_round: false,
    }
}

/// [EFF-1, EFF-2] the redundant rejection of an effect-row entry that the
/// structural checker judged covered, by `covering`, or exhibited by no
/// access: the same deletion, not a second judgment.
pub(crate) fn entry_deletion<S: Clone>(entry: S, covering: Option<String>) -> Redundant<S> {
    Redundant {
        rule: if covering.is_some() { "EFF-1" } else { "EFF-2" },
        site: entry.clone(),
        decided: Decided::Entry { covering },
        deciding_facts: Vec::new(),
        repair: Repair {
            deletion: Deletion::RemoveRowEntry { entry },
            then_unreachable: Vec::new(),
            changes: Vec::new(),
            one_a_round: false,
        },
    }
}

/// [FN-11] the statements a deletion that keeps the `keep` branch of the
/// condition leaves unreachable, outermost only and in source order: those the
/// body's entry reaches today, and not with the edge to the dead branch gone.
/// They follow a kept branch that never completes, or an enclosing statement
/// only the dead branch let complete, as a loop its `break` alone left.
pub(crate) fn then_unreachable(form: &IrFunction, at: &Condition, keep: bool) -> Vec<NodePath> {
    let IrTerminator::Match { targets, .. } = &form.blocks[at.block.index()].terminator else {
        return Vec::new();
    };
    let dead = targets
        .iter()
        .find(|target| target.tag != u32::from(keep))
        .map(|target| (at.block, target.block));
    let (before, after) = (reached(form, None), reached(form, dead));
    let gone =
        |region: &IrRegion| before.contains(&region.entry.0) && !after.contains(&region.entry.0);
    let regions = &form.analysis.regions;
    let dead_arm = arm_of(form, at.block, u32::from(!keep));
    let mut found = Vec::new();
    for (index, region) in regions.iter().enumerate() {
        let inside = region
            .parent
            .is_some_and(|parent| gone(&regions[parent.index()]));
        if Some(index) == dead_arm || inside || !gone(region) {
            continue;
        }
        if let Some(node) = region.node {
            let node = &form.analysis.nodes[node.index()];
            if !found.contains(node) {
                found.push(node.clone());
            }
        }
    }
    found
}

/// The blocks the body's entry reaches without the edge `cut`.
fn reached(form: &IrFunction, cut: Option<(IrBlockId, IrBlockId)>) -> BTreeSet<u32> {
    let mut found = BTreeSet::from([0]);
    let mut open = vec![IrBlockId(0)];
    while let Some(block) = open.pop() {
        for next in successors(form, block) {
            if cut != Some((block, next)) && found.insert(next.0) {
                open.push(next);
            }
        }
    }
    found
}

/// The link before `link` in its chain, with the block its condition ends,
/// where `link` is a later link: the whole of an earlier link's else branch.
fn earlier_link(form: &IrFunction, link: usize) -> Option<(usize, IrBlockId)> {
    let regions = &form.analysis.regions;
    let arm = regions[link].parent?.index();
    if regions[arm].kind != IrRegionKind::Arm {
        return None;
    }
    let outer = regions[arm].parent?.index();
    let fork = fork_of(form, regions[arm].entry)?;
    let bool_match = matches!(
        &form.blocks[fork.index()].terminator,
        IrTerminator::Match {
            enum_type: IrEnumType::Bool,
            ..
        }
    );
    let alone = regions.iter().enumerate().all(|(index, region)| {
        region.parent.map(|parent| parent.index()) != Some(arm) || index == link
    });
    (matches!(
        regions[outer].kind,
        IrRegionKind::Branch | IrRegionKind::Initializer(_)
    ) && bool_match
        && arm_of(form, fork, 0) == Some(arm)
        && alone)
        .then_some((outer, fork))
}

/// [OP-5, STOR-3, TYPE-12, WAIT-3] what deleting the test of the condition
/// and keeping its `keep` branch changes: it loses a call the condition makes,
/// or delays a join the checker's join plan says it moves
/// ([`crate::semantic::model::CheckedMovedJoin`]), or
/// a release that does work, where the deletion leaves the branch's
/// statements in the enclosing block and an edge from the branch to what
/// follows the whole statement releases a binding the branch's own block
/// declares. A later link keeps its branch as a block of its chain, and a
/// branch that returns, or leaves for a loop, releases where it does today. A
/// condition that calls a function delays a join also where its call, left as
/// a statement in front of the kept branch's, would run before the join.
pub(crate) fn changes(
    state: &mut State<'_>,
    form: &IrFunction,
    function: &CheckedFunction,
    at: &Condition,
    keep: bool,
) -> Result<Vec<Change>, StateFailure> {
    let calls = calls(form, at);
    let moved = |earlier: bool| {
        function.waiting.moved_joins.iter().any(|moved| {
            moved.link == at.link
                && moved.keep == keep
                && moved.earlier == earlier
                && moved.condition_stays == calls
        })
    };
    let mut changes = Vec::new();
    if moved(true) {
        changes.push(Change::EarlierJoin);
    }
    if calls {
        changes.push(Change::LostCall);
    }
    if moved(false) || delays_release(state, form, at, keep)? {
        changes.push(Change::BlockEnd);
    }
    Ok(changes)
}

/// Whether evaluating the condition calls a function: an instruction of its
/// block that stands in the condition's expression is a call.
fn calls(form: &IrFunction, at: &Condition) -> bool {
    let block = &form.blocks[at.block.index()];
    block
        .instructions
        .iter()
        .zip(&block.origins)
        .any(|(instruction, origin)| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
            ) && form.analysis.nodes[origin.node.index()]
                .components()
                .starts_with(at.site.components())
        })
}

fn delays_release(
    state: &mut State<'_>,
    form: &IrFunction,
    at: &Condition,
    keep: bool,
) -> Result<bool, StateFailure> {
    let Some(kept) = arm_of(form, at.block, u32::from(keep)) else {
        return Ok(false);
    };
    if earlier_link(form, at.region).is_some() {
        return Ok(false);
    }
    // The bindings a statement of the kept block itself declares.
    let mut declared = Vec::new();
    for (instruction, origin) in form
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins))
    {
        let root = match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind {
                root,
                declares: true,
                ..
            }) => *root,
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                place,
                declares: true,
                ..
            }) => form.analysis.places[place.index()].base,
            _ => continue,
        };
        if form.analysis.regions[origin.statement.index()]
            .parent
            .map(|parent| parent.index())
            == Some(kept)
        {
            declared.push(root);
        }
    }
    for block in continuing(form, at.region, kept) {
        for (index, instruction) in form.blocks[block.index()].instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Release { place }) = instruction
            else {
                continue;
            };
            let released = &form.analysis.places[place.index()];
            if !declared.contains(&released.base) {
                continue;
            }
            let whole = released.steps.len();
            // A type the state does not give is taken to do work: the test
            // is then listed and nothing is deleted.
            let works = match state.place_type(Point { block, index }, *place, whole)? {
                Some(ty) => state.release_does_work(ty)?,
                None => true,
            };
            if works {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The arm region the edge of `block`'s match that selects `tag` enters.
fn arm_of(form: &IrFunction, block: IrBlockId, tag: u32) -> Option<usize> {
    let IrTerminator::Match { targets, .. } = &form.blocks[block.index()].terminator else {
        return None;
    };
    targets
        .iter()
        .find(|target| target.tag == tag)
        .and_then(|target| arm(form, target.block))
}

/// The block whose match enters `entry`.
fn fork_of(form: &IrFunction, entry: IrBlockId) -> Option<IrBlockId> {
    form.blocks.iter().position(|body| {
        matches!(&body.terminator, IrTerminator::Match { targets, .. } if targets.iter().any(|target| target.block == entry))
    })
    .and_then(IrBlockId::from_index)
}

/// The blocks of the arm region `arm` of the link region `link` that jump to
/// the link's join.
fn continuing(form: &IrFunction, link: usize, arm: usize) -> Vec<IrBlockId> {
    let joins = joins(form, link);
    region_blocks(&form.analysis.regions[arm])
        .into_iter()
        .filter(|block| {
            matches!(
                &form.blocks[*block as usize].terminator,
                IrTerminator::Jump { target, .. } if joins.contains(&target.0)
            )
        })
        .map(IrBlockId)
        .collect()
}

/// The blocks a region's instructions may stand in.
fn region_blocks(region: &IrRegion) -> BTreeSet<u32> {
    std::iter::once(region.entry.0)
        .chain(region.blocks.clone())
        .collect()
}

/// The blocks of the link region `link` that lie in none of its arms: the
/// ones its completing arms jump to.
fn joins(form: &IrFunction, link: usize) -> BTreeSet<u32> {
    let regions = &form.analysis.regions;
    let in_arms = regions
        .iter()
        .filter(|region| {
            region.kind == IrRegionKind::Arm
                && region.parent.map(|parent| parent.index()) == Some(link)
        })
        .flat_map(region_blocks)
        .collect::<BTreeSet<_>>();
    regions[link]
        .blocks
        .clone()
        .filter(|block| !in_arms.contains(block))
        .collect()
}
