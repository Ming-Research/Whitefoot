//! The redundancy judgments of the new checker [OP-5, PRF-1, EFF-1, EFF-2]:
//! a branch condition is rejected when its basis [DER-3] decides it, as
//! redundant where deleting its test alone does what the program did and as
//! decided where it does not. A certificate's redundancy is the certificate check's judgment
//! ([`super::certificate`]), made in PRF-1's order, and an effect-row
//! entry's, covered by another entry or exhibited by no access, the
//! structural checker's; this module only turns each into the same deletion.
//!
//! Each such form is one [`Redundant`] with a [`Repair`]: the one structured
//! deletion the request that deletes redundant source carries out [DIAG-3],
//! the statements the deletion leaves unreachable [FN-11], which the
//! repair's words direct deleting too and the request lists for a person,
//! and whether the deletion delays a release or a join, which makes a
//! condition decided. Whether the kept branch leaves a form its binding can take is
//! read off the source where the deletion is carried out. A condition's
//! carries the facts that decide it, spelled as source.
//!
//! The compiler's tests supply the relation each branch edge publishes
//! [STATE-2] through the stand-in's implementation of [`EdgeRelations`].

use std::collections::BTreeSet;

use super::certificate::Outcome as Certificate;
use super::certificate::recording::NotPosed as CertificateNotPosed;
use super::certificate::rejection::{Condition as CertificateCondition, Prf1, Rejection};
use super::derive::{basis, basis_with};
use super::relation::{Atom, CompareOp, Relation};
use super::state::facts::{Fact, Selected};
use super::state::values::{Node, ValueId};
use super::state::{Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConstant, IrEnumType, IrFunction, IrInstruction, IrOperation, IrProof,
    IrRegion, IrRegionKind, IrRootKey, IrTerminator,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedFunction, CheckedType};
use crate::semantic::obligations::ObligationSubject;

/// The relation a branch edge publishes [STATE-2], from the fact source
/// that owns the condition's form.
pub(crate) trait EdgeRelations {
    /// The relation the edge of `block`'s two-way match that selects `tag`
    /// publishes, or `None` where no fact source states one.
    fn edge(&mut self, state: &mut State<'_>, block: IrBlockId, tag: u32) -> Result<Option<Relation<ValueId>>, StateFailure>;
}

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

/// Why a redundancy judgment was not posed.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum NotPosed {
    /// No fact source states the relation an edge publishes: a truth-row
    /// combination, a domain query or another condition the stand-in does
    /// not form.
    NoEdgeRelation,
    /// A concrete instance of a generic body.
    ConcreteInstance,
    /// No certificate target over values: relation formation formed no
    /// plain relation, or the state names no value for one of its reads.
    NoTarget,
    /// A certificate with a step in a spelling the draft's grammar does not
    /// admit [PRF-1].
    RetiredStep,
    /// A certificate the certificate check rejects at a condition PRF-1
    /// names before its redundancy: a step's formation or multiplicity, or
    /// a named step's lookups [PRF-2].
    EarlierRejection,
    /// A certificate the certificate check stops on as unsupported, a
    /// capability gap of the new checker, with no verdict.
    Unsupported,
}

/// A judgment, or why it was not posed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Posed<T> {
    Judged(T),
    NotPosed(NotPosed),
}

/// One branch condition of a body: its two-way match and its link.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Condition {
    /// The condition's expression, where [OP-5] rejects.
    pub(crate) site: NodePath,
    /// The block whose match the condition ends.
    pub(crate) block: IrBlockId,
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
    Truth(bool),
    /// A certificate's target, which its basis decides in the entering
    /// state.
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
    /// Whether the deletion delays, to the end of the enclosing block, a
    /// release that does work or a join of a started strand, which the kept
    /// branch's block makes at its end or on delivery. The condition is then decided and not redundant [OP-5]: the
    /// request carries nothing out and lists the test.
    pub(crate) delays_block_end: bool,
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
    /// Deletes a local invariant's certificate, its steps and braces
    /// [PRF-1].
    RemoveUseBlock { invariant: S },
    /// Deletes an entry of a definition's effect row, and the same entry of
    /// the row of the declaration that corresponds to it [EFF-1, EFF-2,
    /// MOD-7].
    RemoveRowEntry { entry: S },
}

impl<S> Repair<S> {
    /// The same repair at other sites.
    pub(crate) fn map<T>(self, mut site: impl FnMut(S) -> T) -> Repair<T> {
        Repair {
            deletion: match self.deletion {
                Deletion::RemoveTest { link, keep } => Deletion::RemoveTest { link: site(link), keep },
                Deletion::ResolveValueIf { link, keep } => Deletion::ResolveValueIf { link: site(link), keep },
                Deletion::RemoveUseBlock { invariant } => Deletion::RemoveUseBlock {
                    invariant: site(invariant),
                },
                Deletion::RemoveRowEntry { entry } => Deletion::RemoveRowEntry { entry: site(entry) },
            },
            then_unreachable: self.then_unreachable.into_iter().map(site).collect(),
            delays_block_end: self.delays_block_end,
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
            targets,
            ..
        } = &body.terminator
        else {
            continue;
        };
        let Some(site) = body.instructions.iter().rev().find_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record })) => function
                .obligations
                .get(*record as usize)
                .filter(|record| record.subject == ObligationSubject::Condition)
                .map(|record| record.site.clone()),
            _ => None,
        }) else {
            continue;
        };
        let Some(region) = targets.iter().find_map(|target| {
            arm(form, target.block).and_then(|arm| form.analysis.regions[arm].parent.map(|parent| parent.index()))
        }) else {
            continue;
        };
        let link = &form.analysis.regions[region];
        let Some(node) = link.node else {
            continue;
        };
        found.push(Condition {
            site,
            block: IrBlockId(u32::try_from(block).unwrap_or(u32::MAX)),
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

/// [OP-5] the judgment of one branch condition at its query point, after
/// its own evaluation and before its edges' facts: `None` where it is
/// admitted, either because the basis finds the state contradictory, which
/// is asked first, or because neither edge's relation is decided.
pub(crate) fn condition(
    state: &mut State<'_>,
    form: &IrFunction,
    function: &CheckedFunction,
    at: &Condition,
    instance: Instance,
    edges: &mut dyn EdgeRelations,
) -> Result<Posed<Option<Redundant<NodePath>>>, StateFailure> {
    if instance == Instance::Concrete {
        return Ok(Posed::NotPosed(NotPosed::ConcreteInstance));
    }
    let point = state.end(at.block);
    if basis(state, point, None)? {
        return Ok(Posed::Judged(None));
    }
    let (Some(true_edge), Some(false_edge)) = (edges.edge(state, at.block, 1)?, edges.edge(state, at.block, 0)?) else {
        return Ok(Posed::NotPosed(NotPosed::NoEdgeRelation));
    };
    for (truth, relation) in [(true, &true_edge), (false, &false_edge)] {
        if basis(state, point, Some(relation))? {
            let deciding = deciding(state, point, relation)?;
            let keep = truth;
            let deletion = if at.value {
                Deletion::ResolveValueIf {
                    link: at.link.clone(),
                    keep,
                }
            } else {
                Deletion::RemoveTest {
                    link: at.link.clone(),
                    keep,
                }
            };
            return Ok(Posed::Judged(Some(Redundant {
                rule: "OP-5",
                site: at.site.clone(),
                decided: Decided::Truth(truth),
                deciding_facts: deciding.iter().map(|fact| spell_fact(state, form, function, fact)).collect(),
                repair: Repair {
                    deletion,
                    then_unreachable: then_unreachable(form, at, keep),
                    delays_block_end: delays_block_end(state, form, function, at, keep)?,
                },
            })));
        }
    }
    Ok(Posed::Judged(None))
}

/// [PRF-1] the redundancy of the certificate of the local invariant at
/// `invariant`, read from the certificate check's `verdict`, which judges it
/// in PRF-1's order: a redundant rejection deletes the certificate; a
/// rejection at a condition the order names first, a step spelling the
/// draft retires or a stop as unsupported leaves it unjudged; and any other
/// verdict comes after it and admits the certificate. Not a second
/// judgment.
pub(crate) fn certificate(
    invariant: &NodePath,
    verdict: &Result<Certificate, CertificateNotPosed>,
) -> Posed<Option<Redundant<NodePath>>> {
    let certificate = match verdict {
        Err(CertificateNotPosed::Retired(_)) => return Posed::NotPosed(NotPosed::RetiredStep),
        Ok(certificate) => certificate,
    };
    match certificate {
        Certificate::Rejected(Rejection::Prf1(Prf1 {
            condition: CertificateCondition::Redundant,
            ..
        })) => Posed::Judged(Some(Redundant {
            rule: "PRF-1",
            site: invariant.clone(),
            decided: Decided::Target,
            deciding_facts: Vec::new(),
            repair: Repair {
                deletion: Deletion::RemoveUseBlock {
                    invariant: invariant.clone(),
                },
                then_unreachable: Vec::new(),
                delays_block_end: false,
            },
        })),
        Certificate::Rejected(Rejection::Prf1(Prf1 {
            condition: CertificateCondition::Formation | CertificateCondition::Multiplicity { .. },
            ..
        })
        | Rejection::Prf2(_)) => Posed::NotPosed(NotPosed::EarlierRejection),
        Certificate::Unsupported(_) => Posed::NotPosed(NotPosed::Unsupported),
        Certificate::Holds | Certificate::TargetNotDerived(_) | Certificate::Rejected(Rejection::Prf1(_)) => {
            Posed::Judged(None)
        }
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
            delays_block_end: false,
        },
    }
}

/// A set of the facts at `point` with which the basis still decides
/// `relation` and from which no one fact can be left out: each fact in turn
/// is left out where the rest still decide it.
fn deciding(state: &mut State<'_>, point: Point, relation: &Relation<ValueId>) -> Result<Vec<Fact>, StateFailure> {
    let mut kept = state.facts(point)?;
    let mut index = 0;
    while index < kept.len() {
        let mut fewer = kept.clone();
        fewer.remove(index);
        if basis_with(state, point, &fewer, Some(relation))?.0 {
            kept = fewer;
        } else {
            index += 1;
        }
    }
    Ok(kept)
}

/// [FN-11] the statements a deletion that keeps the `keep` branch of the
/// condition leaves unreachable: where the kept arm never completes
/// normally, each later statement of the block the whole statement stands
/// in. A later link of a chain stands for the whole chain where every
/// earlier link's selected branch never completes either; the whole chain
/// of a value `if` is its `let` statement.
pub(crate) fn then_unreachable(form: &IrFunction, at: &Condition, keep: bool) -> Vec<NodePath> {
    let regions = &form.analysis.regions;
    let Some(kept) = arm_of(form, at.block, u32::from(keep)) else {
        return Vec::new();
    };
    if completes(form, at.region, kept) {
        return Vec::new();
    }
    let mut statement = at.region;
    while let Some((outer, fork)) = earlier_link(form, statement)
        && arm_of(form, fork, 1).is_some_and(|then| !completes(form, outer, then))
    {
        statement = outer;
    }
    let Some(parent) = regions[statement].parent else {
        return Vec::new();
    };
    let mut later = Vec::new();
    for (index, region) in regions.iter().enumerate() {
        if index > statement
            && region.parent == Some(parent)
            && let Some(node) = region.node
        {
            let node = &form.analysis.nodes[node.index()];
            if !later.contains(node) {
                later.push(node.clone());
            }
        }
    }
    later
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
    let alone = regions
        .iter()
        .enumerate()
        .all(|(index, region)| region.parent.map(|parent| parent.index()) != Some(arm) || index == link);
    (matches!(regions[outer].kind, IrRegionKind::Branch | IrRegionKind::Initializer(_))
        && bool_match
        && arm_of(form, fork, 0) == Some(arm)
        && alone)
        .then_some((outer, fork))
}

/// [WAIT-3] whether deleting the test of `at` and keeping the arm `kept` delays
/// the join of a strand that a statement of the arm's own block started. A
/// join at the block's end is delayed. So is one before a statement that joins
/// only because it delivers to the binding of a value `if`: with the test
/// deleted that statement is the binding's own value and leaves no block. A
/// join before a statement that names the started call's binding, or that
/// leaves by another edge, stays where it is.
fn delays_join(form: &IrFunction, function: &CheckedFunction, at: &Condition, kept: usize) -> bool {
    let regions = &form.analysis.regions;
    form.blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins))
        .filter(|(instruction, _)| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { .. }))
        })
        .map(|(_, origin)| origin.statement.index())
        .filter(|start| regions[*start].parent.map(|parent| parent.index()) == Some(kept))
        .any(|start| {
            let plan = regions[start].node.and_then(|node| {
                let statement = &form.analysis.nodes[node.index()];
                function.waiting.context_awaits.iter().find(|plan| plan.statement == *statement)
            });
            // A join with no plan is taken to be delayed: the test is then
            // listed and nothing is deleted.
            plan.is_none_or(|plan| {
                plan.before.is_none() || (at.value && !plan.named && delivers_alone(form, at.region, start))
            })
        })
}

/// Whether the first statement after `start` in its block that has an edge
/// out of the block has edges to the join of the link `link` and no other.
fn delivers_alone(form: &IrFunction, link: usize, start: usize) -> bool {
    let regions = &form.analysis.regions;
    let siblings = (start + 1..regions.len())
        .filter(|index| regions[*index].parent == regions[start].parent)
        .collect::<Vec<_>>();
    let joins = joins(form, link);
    for (position, statement) in siblings.iter().enumerate() {
        let mut within = region_blocks(&regions[*statement]);
        // The block the next statement starts in ends by an edge of that one.
        if let Some(next) = siblings.get(position + 1) {
            within.remove(&regions[*next].entry.0);
        }
        let mut leaves = false;
        for block in &within {
            match &form.blocks[*block as usize].terminator {
                IrTerminator::Return { .. } => return false,
                IrTerminator::Jump { target, .. } if joins.contains(&target.0) => leaves = true,
                IrTerminator::Jump { target, .. }
                    if !within.contains(&target.0)
                        && siblings.get(position + 1).is_none_or(|next| regions[*next].entry != *target) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        if leaves {
            return true;
        }
    }
    false
}

/// [OP-5, STOR-3, TYPE-12, WAIT-3] whether deleting the test of the condition
/// and keeping its `keep` branch delays a release that does work or a join:
/// the deletion leaves the branch's statements in the enclosing block, and an
/// edge from the branch to what follows the whole statement releases a
/// binding the branch's own block declares, or a strand that block started is
/// joined there or on delivery ([`delays_join`]). A later link keeps its branch as a
/// block of its chain, and a branch that returns, or leaves for a loop,
/// releases and joins where it does today.
pub(crate) fn delays_block_end(
    state: &mut State<'_>,
    form: &IrFunction,
    function: &CheckedFunction,
    at: &Condition,
    keep: bool,
) -> Result<bool, StateFailure> {
    let Some(kept) = arm_of(form, at.block, u32::from(keep)) else {
        return Ok(false);
    };
    if earlier_link(form, at.region).is_some() {
        return Ok(false);
    }
    if delays_join(form, function, at, kept) {
        return Ok(true);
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
                root, declares: true, ..
            }) => *root,
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                place, declares: true, ..
            }) => form.analysis.places[place.index()].base,
            _ => continue,
        };
        if form.analysis.regions[origin.statement.index()].parent.map(|parent| parent.index()) == Some(kept) {
            declared.push(root);
        }
    }
    for block in continuing(form, at.region, kept) {
        for (index, instruction) in form.blocks[block.index()].instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Release { place }) = instruction else {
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

/// Whether the arm region `arm` of the link region `link` completes
/// normally: one of its blocks jumps to the link's join.
fn completes(form: &IrFunction, link: usize, arm: usize) -> bool {
    !continuing(form, link, arm).is_empty()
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
    std::iter::once(region.entry.0).chain(region.blocks.clone()).collect()
}

/// The blocks of the link region `link` that lie in none of its arms: the
/// ones its completing arms jump to.
fn joins(form: &IrFunction, link: usize) -> BTreeSet<u32> {
    let regions = &form.analysis.regions;
    let in_arms = regions
        .iter()
        .filter(|region| region.kind == IrRegionKind::Arm && region.parent.map(|parent| parent.index()) == Some(link))
        .flat_map(region_blocks)
        .collect::<BTreeSet<_>>();
    regions[link]
        .blocks
        .clone()
        .filter(|block| !in_arms.contains(block))
        .collect()
}

/// One fact spelled as the writer would write it [DIAG-1]: a relation over
/// the values its terms name, combined by the truth rows [OP-17]; a
/// selection as the comparison with the selected variant or integer; a
/// guarded fact with the condition it holds under described in words; a
/// fact that holds when another does with both spelled; and a row's fact
/// for each integer, or a range clause [REL-1], described in words, since
/// the stand-in whose states this judges forms neither.
pub(crate) fn spell_fact(state: &State<'_>, form: &IrFunction, function: &CheckedFunction, fact: &Fact) -> String {
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation } => spell_relation(state, form, function, relation),
        Fact::Selection { value, selected } => {
            let ty = state.type_of(*value);
            let spelled = spell_value(state, form, function, *value);
            let suffix = integer_suffix(ty).unwrap_or_default();
            match selected {
                Selected::Tag(tag) => match ty.and_then(|ty| state.variant(ty, *tag)) {
                    Some((name, true)) => format!("{spelled} == {name}()"),
                    Some((name, false)) => format!(
                        "{spelled} is {}",
                        crate::diagnostic_repairs::described(&format!("a {name} value"))
                    ),
                    None => format!(
                        "{spelled} is {}",
                        crate::diagnostic_repairs::described("the variant an earlier match selected")
                    ),
                },
                Selected::Integer(integer) => format!("{spelled} == {integer}{suffix}"),
                Selected::Other(excluded) => truth_row(
                    "band",
                    excluded
                        .iter()
                        .map(|integer| format!("{spelled} != {integer}{suffix}"))
                        .collect(),
                ),
            }
        }
        // The basis holds a guarded fact only on the arms of its join that
        // keep it, so the spelling says so.
        Fact::Guarded { fact, .. } => format!(
            "{} {}",
            spell_fact(state, form, function, fact),
            crate::diagnostic_repairs::described("on the paths through an earlier join that keep it")
        ),
        Fact::When { guard, fact } => format!(
            "{} {} {}",
            spell_fact(state, form, function, fact),
            crate::diagnostic_repairs::described("when"),
            spell_fact(state, form, function, guard)
        ),
        Fact::Family { .. } => {
            crate::diagnostic_repairs::described("a fact a row's result states for each integer from zero up")
        }
        Fact::Clause { .. } => crate::diagnostic_repairs::described("a range clause of the contract"),
        Fact::Instance(_) => crate::diagnostic_repairs::described("an instance of a range clause a certificate step names"),
    }
}

/// The parts combined by the two-place truth row `row` [OP-17], nested to
/// the right: `True()` for no part of `band`, `False()` for none of `bor`.
fn truth_row(row: &str, mut parts: Vec<String>) -> String {
    let Some(mut joined) = parts.pop() else {
        return (if row == "band" { "True()" } else { "False()" }).to_owned();
    };
    while let Some(part) = parts.pop() {
        joined = format!("{row}({part}, {joined})");
    }
    joined
}

fn spell_relation(state: &State<'_>, form: &IrFunction, function: &CheckedFunction, relation: &Relation<ValueId>) -> String {
    match relation {
        Relation::True => "True()".to_owned(),
        Relation::False => "False()".to_owned(),
        Relation::Not(inner) => format!("bnot({})", spell_relation(state, form, function, inner)),
        Relation::And(parts) | Relation::Or(parts) => truth_row(
            if matches!(relation, Relation::And(_)) { "band" } else { "bor" },
            parts
                .iter()
                .map(|part| spell_relation(state, form, function, part))
                .collect(),
        ),
        Relation::Atom(Atom::Compare(atom)) => {
            // terms + constant OP 0, written as left OP right with every
            // coefficient positive and the constant on the right.
            let suffix = atom
                .terms()
                .iter()
                .find_map(|(value, _)| integer_suffix(state.type_of(*value)))
                .unwrap_or_default();
            let mut left = Vec::new();
            let mut right = Vec::new();
            for (value, coefficient) in atom.terms() {
                let spelled = spell_value(state, form, function, *value);
                let term = if coefficient.is_one_or_minus_one() {
                    spelled
                } else {
                    format!("{}{suffix} * {spelled}", coefficient.abs())
                };
                if coefficient.is_positive() { left.push(term) } else { right.push(term) }
            }
            // A positive constant stands on the left and a negative one on
            // the right, so every literal written is nonnegative.
            let constant = atom.constant();
            if constant.is_positive() {
                left.push(format!("{constant}{suffix}"));
            } else if constant.is_negative() {
                right.push(format!("{}{suffix}", constant.abs()));
            }
            let side = |terms: Vec<String>| if terms.is_empty() { format!("0{suffix}") } else { terms.join(" + ") };
            let (left, right) = (side(left), side(right));
            let op = match atom.op() {
                CompareOp::Eq => "==",
                CompareOp::Ne => "!=",
                CompareOp::Le => "<=",
            };
            format!("{left} {op} {right}")
        }
        Relation::Atom(Atom::Domain(_)) => crate::diagnostic_repairs::described("a domain condition"),
    }
}

/// The suffix an integer literal of this type is written with.
fn integer_suffix(ty: Option<CheckedType>) -> Option<String> {
    let Some(CheckedType::Integer(integer)) = ty else {
        return None;
    };
    Some(format!("_{}{}", if integer.signed() { "i" } else { "u" }, integer.width()))
}

/// One value spelled as the writer would write it: a parameter by its name,
/// an integer literal or constant as a literal of its type, and any other
/// value described in words.
fn spell_value(state: &State<'_>, form: &IrFunction, function: &CheckedFunction, value: ValueId) -> String {
    match state.node(value) {
        Node::Entry { root, path } if path.is_empty() => {
            if let Some(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))) =
                form.analysis.roots.get(root.index()).map(|root| root.key)
                && let Some(parameter) = function.parameters.iter().find(|parameter| parameter.binding == binding)
            {
                return parameter.name.clone();
            }
            crate::diagnostic_repairs::described("a value at entry")
        }
        Node::Constant(integer) => format!("{integer}{}", integer_suffix(state.type_of(value)).unwrap_or_default()),
        Node::Operation { row, operands } if operands.is_empty() => match state.operation_row(*row) {
            Some(IrOperation::Constant(IrConstant::Integer { bits, .. })) => literal(*bits, state.type_of(value)),
            _ => crate::diagnostic_repairs::described("a computed value"),
        },
        Node::Opaque(ir) => form
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation: IrOperation::Constant(IrConstant::Integer { bits, .. }),
                    ..
                } if result == ir => Some(literal(*bits, state.type_of(value))),
                _ => None,
            })
            .unwrap_or_else(|| crate::diagnostic_repairs::described("a computed value")),
        _ => crate::diagnostic_repairs::described("a computed value"),
    }
}

/// The literal of the integer whose bits are `bits` at `ty`.
fn literal(bits: u64, ty: Option<CheckedType>) -> String {
    let suffix = integer_suffix(ty).unwrap_or_default();
    match ty {
        Some(CheckedType::Integer(integer)) if integer.signed() => {
            let width = u32::from(integer.width());
            let shift = 64 - width;
            let signed = i64::from_ne_bytes((bits << shift).to_ne_bytes()) >> shift;
            format!("{signed}{suffix}")
        }
        _ => format!("{bits}{suffix}"),
    }
}
