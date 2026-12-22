//! The payload a rejection of a goal this block forms carries [OP-4, OP-17,
//! REL-6] and its repair [DIAG-5]. Every value a payload or a repair names
//! is spelled by [`spell`]: by the source text of the read or operation that
//! gave it while that text still names it, and otherwise described in words
//! (decisions `payloads-spell-constructs-as-written` and
//! `unwritable-values-are-described-in-words`); the repair's routes follow
//! the goal's disposition (decision `repair-routes-follow-the-goal`), in the
//! one module of repair words.
//!
//! A goal over a ceiling of the derivation has the disposition over a
//! ceiling [DER-2, DIAG-1], and its repair moves the computation that
//! reaches the construct into a function whose `ensures` gives only what
//! the goal reads, so that fewer facts reach it (decision
//! `over-ceiling-goal-moves-its-computation-out`): each route an unproved
//! goal offers adds a fact, which leaves the problem over the ceiling.

use super::Walk;
use super::super::derive::Outcome;
use super::super::derive::instances::Ceiling;
use super::derivation::Judged;
use super::obligations::{Formed, RecordKind};
use super::range_text;
use super::Claim;
use super::contracts::Binder;
use crate::NodePath;
use crate::diagnostic_repairs::{DESCRIBED_CLOSE, DESCRIBED_OPEN, described, sources as words};
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConstant, IrInstruction, IrNodeId, IrOperation, IrPlaceId, IrStep, IrValueId,
};
use crate::semantic::entailment::integer_value;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Atom, CompareOp, DomainAtom, Linear, Read, Relation, Root, Version};
use crate::semantic::kernel::state::facts::{ClauseRoots, relation_keys};
use crate::semantic::kernel::state::values::{Condition, Node, ValueId};
use crate::semantic::kernel::state::{Point, State, StateFailure, integer_range};
use crate::semantic::model::{CheckedType, FloatType, FunctionId, IntegerType};

/// Where a value a read or an operation gave comes from.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Origin {
    pub(crate) point: Point,
    pub(crate) node: IrNodeId,
    /// The place a read read.
    pub(crate) place: Option<IrPlaceId>,
    pub(crate) result: IrValueId,
}

/// A goal's disposition [DIAG-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Disposition {
    Refuted,
    Unproved,
    /// The problem exceeds this ceiling of the derivation [DER-2].
    OverCeiling(Ceiling),
}

/// The place a contract's or an invariant's relation is written, as REL-3's
/// table names its row, and for a type invariant the site that owes it
/// [REL-6].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Place {
    Requirement,
    Postcondition,
    TypeInvariant(TypeSite),
    LoopHeaderInvariant,
    LocalInvariant,
}

/// Where a type invariant is owed [REL-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSite {
    /// As a requirement of a call.
    Call,
    /// As a postcondition at an exit.
    Exit,
    /// At a formation of a value of the type.
    Formation,
}

/// What a rejection of a goal carries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Payload {
    pub(crate) rule: &'static str,
    /// The place of a contract's or an invariant's relation [REL-6].
    pub(crate) place: Option<Place>,
    /// The construct that poses the goal, as written.
    pub(crate) construct: String,
    /// The obligation: the goal's relation, spelled.
    pub(crate) obligation: String,
    pub(crate) disposition: Disposition,
    /// The clause, as written, for a contract's goal [REL-6].
    pub(crate) clause: Option<String>,
    /// The instance a contract's goal is judged of [REL-6, DIAG-1]: the
    /// callee of a call's requirement, the function itself at its exits.
    pub(crate) instance: Option<String>,
    /// A contract's first atom not derived, spelled [REL-6]: the failed
    /// endpoint condition, the first residual relation or the obligation
    /// where the judgment has no finer residual.
    pub(crate) first_not_derived: Option<String>,
    /// The repair's alternatives [DIAG-5].
    pub(crate) repairs: Vec<String>,
}

/// The payload of `formed`'s rejection, where `judged` does not prove it.
pub(crate) fn payload(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    judged: &Judged,
) -> Result<Option<Payload>, StateFailure> {
    let disposition = match &judged.outcome {
        Outcome::Proved => return Ok(None),
        Outcome::Refuted => Disposition::Refuted,
        Outcome::Open { .. } => Disposition::Unproved,
        Outcome::OverCeiling(ceiling) => Disposition::OverCeiling(*ceiling),
    };
    let (rule, place) = match formed.kind {
        RecordKind::Bounds => ("OP-4", None),
        RecordKind::RequirementBounds => ("REL-6", Some(Place::Requirement)),
        RecordKind::IntegerDomain | RecordKind::ConversionDomain => ("OP-17", None),
        RecordKind::RangeFormation(_) => ("REF-4", None),
        RecordKind::CallRequirement => ("REL-6", Some(Place::Requirement)),
        RecordKind::RangeEndpoints => ("REL-6", Some(Place::Requirement)),
        RecordKind::Postcondition => ("REL-6", Some(Place::Postcondition)),
        RecordKind::CarriedRequirement => ("REL-6", Some(Place::TypeInvariant(TypeSite::Call))),
        RecordKind::CarriedPostcondition => ("REL-6", Some(Place::TypeInvariant(TypeSite::Exit))),
        RecordKind::Construction => ("REL-6", Some(Place::TypeInvariant(TypeSite::Formation))),
        RecordKind::HeaderInvariant => ("REL-6", Some(Place::LoopHeaderInvariant)),
        RecordKind::LocalInvariant => ("REL-6", Some(Place::LocalInvariant)),
        RecordKind::RelationBounds | RecordKind::Other => ("REL-6", None),
    };
    let contract = rule == "REL-6";
    let construct = formed
        .site
        .as_ref()
        .and_then(|site| match formed.kind {
            RecordKind::RequirementBounds => super::contracts::requirement_place(walk, site),
            _ => node_text(walk, state, site),
        })
        .or_else(|| match (formed.kind, &formed.goal.claim, &formed.clause) {
            // The analysis form keeps no node for a range clause.
            (RecordKind::HeaderInvariant, Claim::Clause { .. }, Some(clause)) => Some(format!("invariant {clause}")),
            (RecordKind::RangeEndpoints, _, Some(clause)) => Some(format!("requires {clause}")),
            _ => None,
        })
        .unwrap_or_else(|| described("the construct that owes the goal"));
    let obligation = match &formed.goal.claim {
        Claim::Relation(relation) => spell_relation(walk, state, point, relation)?,
        Claim::Defined(check) => check.spelling.clone(),
        Claim::Clause { .. } => clause_text(walk, state, formed, None),
        Claim::Instance(_) => formed
            .clause
            .clone()
            .unwrap_or_else(|| described("the range clause of the contract")),
    };
    let conclusion = match (&formed.goal.claim, judged.conclusion) {
        (Claim::Clause { clause, .. }, Some(ordinal)) => range_text::conclusion(&obligation, ordinal, clause.conclusions.len()),
        _ => None,
    };
    let first_not_derived = match (contract, &judged.endpoint, judged.residual.first()) {
        (false, _, _) => None,
        (true, Some(atom), _) => Some(match &formed.goal.claim {
            Claim::Clause { .. } => clause_text(walk, state, formed, Some(atom)),
            _ => atom.clone(),
        }),
        (true, None, Some(first)) => Some(spell_relation(walk, state, point, first)?),
        (true, None, None) => Some(conclusion.unwrap_or_else(|| obligation.clone())),
    };
    let repairs = match disposition {
        // A read under an earlier bound variable is defined by that
        // variable's range, which no requirement changes.
        Disposition::Unproved if formed.kind == RecordKind::RangeEndpoints => {
            let read = first_not_derived.as_deref().unwrap_or(&obligation);
            let bound = range_text::bound_names(&obligation);
            if range_text::free_names(read).iter().any(|name| bound.contains(name)) {
                vec![words::change_what_reaches(&construct, read)]
            } else {
                vec![words::add_requirement_before_range(read, &construct)]
            }
        }
        Disposition::Refuted => vec![words::change_what_reaches(&construct, &obligation)],
        Disposition::Unproved => match &formed.goal.claim {
            Claim::Clause { roots, .. } => range_routes(walk, state, point, formed, roots, &construct, &obligation)?,
            _ => routes(walk, state, point, formed, &construct, &obligation)?,
        },
        Disposition::OverCeiling(_) => vec![words::move_computation_out(&construct, &obligation)],
    };
    Ok(Some(Payload {
        rule,
        place,
        construct,
        obligation,
        disposition,
        clause: formed.clause.clone(),
        instance: instance(walk, state, formed),
        first_not_derived,
        repairs,
    }))
}

/// The instance a contract's or an invariant's goal is judged of [REL-6,
/// DIAG-1]: the callee of the call a requirement guards, or the function
/// whose exit owes a postcondition, whose body owes an invariant or whose
/// own requirement reads a subscript.
fn instance(walk: &Walk<'_>, state: &State<'_>, formed: &Formed) -> Option<String> {
    match formed.kind {
        RecordKind::RequirementBounds
        | RecordKind::Postcondition
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::HeaderInvariant
        | RecordKind::RangeEndpoints
        | RecordKind::LocalInvariant => Some(walk.context.names.function.clone()),
        RecordKind::CallRequirement | RecordKind::CarriedRequirement => {
            let (block, index) = formed.guarded?;
            match state.form().blocks.get(block)?.instructions.get(index)? {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. }) => {
                    walk.context.names.functions.get(&call.callee).cloned()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The routes an unproved goal's repair offers. A requirement's read is
/// owed before the body, which no guard reaches: an earlier requirement
/// gives its bound (decision `out-of-order-requirement-is-moved`). For any
/// other goal, a guard always; a
/// requirement where every value it reads is a parameter's entry value,
/// spelled as the entry names each, where it does [REL-3]; a loop invariant
/// inside a loop; a callee's `ensures` for each call result it reads.
fn routes(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    construct: &str,
    obligation: &str,
) -> Result<Vec<String>, StateFailure> {
    if let (RecordKind::RequirementBounds, Some(site), Claim::Relation(goal)) =
        (formed.kind, &formed.site, &formed.goal.claim)
    {
        return Ok(vec![match super::contracts::later_requirement(walk, state, point, site, goal)? {
            Some(clause) => words::move_requirement(&clause, construct, obligation),
            None => words::add_earlier_requirement(construct, obligation),
        }]);
    }
    let mut routes = Vec::new();
    let values = match &formed.goal.claim {
        Claim::Relation(relation) => {
            let mut values = Vec::new();
            relation_keys(relation, &mut values);
            values
        }
        // [`range_routes`] gives a range clause's.
        Claim::Clause { .. } => Vec::new(),
        Claim::Instance(instance) => instance.named(),
        Claim::Defined(_) => Vec::new(),
    };
    if !values.is_empty() && values.iter().all(|value| entry_held(state, *value, 0)) {
        let requirement = match &formed.goal.claim {
            Claim::Relation(relation) => required(walk, state, relation)?,
            _ => Some(obligation.to_owned()),
        };
        if let Some(requirement) = requirement {
            routes.push(words::add_requirement(&requirement));
        }
    }
    if state.in_loop(point.block) {
        routes.push(words::add_loop_invariant(obligation));
    }
    let mut callees = values
        .iter()
        .filter_map(|value| written_callee(walk, state, *value))
        .collect::<Vec<_>>();
    callees.dedup();
    for callee in callees {
        routes.push(words::add_callee_ensures(&callee, obligation));
    }
    routes.push(words::add_guard(construct, obligation));
    Ok(routes)
}

/// The routes an unproved range clause's repair offers, each where the clause
/// it writes forms [REL-3]: at a call, a requirement of the function, for a
/// goal over its parameters' entry values, spelled in its parameters alone
/// and named as no other clause of its contract; a loop invariant around a
/// call in a loop; an `ensures` of each written function whose result it
/// reads. No guard states a range clause, so where none of these serves, the
/// repair changes what reaches the construct.
fn range_routes(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    roots: &ClauseRoots,
    construct: &str,
    obligation: &str,
) -> Result<Vec<String>, StateFailure> {
    let mut values = Vec::with_capacity(roots.len());
    for (_, _, root) in roots {
        values.extend(state.read_root(*root, &[], &[])?);
    }
    let mut routes = Vec::new();
    let written = !obligation.contains(DESCRIBED_OPEN);
    let parameter = |name: &&str| walk.context.function.parameters.iter().any(|parameter| parameter.name == **name);
    let (contracts, function) = (walk.context.contracts, walk.context.function.id);
    let named = |contract: &super::contracts::Contract| {
        range_text::clause_name(&contract.spelling).is_some_and(|name| range_text::clause_name(obligation) == Some(name))
    };
    let requirement = written
        && formed.kind == RecordKind::CallRequirement
        && range_text::free_names(obligation).iter().all(parameter)
        && !range_text::bound_names(obligation).iter().any(parameter)
        && !contracts.requirements(function).iter().chain(contracts.postconditions(function)).any(named);
    if requirement && !values.is_empty() && values.iter().all(|value| entry_held(state, *value, 0)) {
        routes.push(words::add_requirement(obligation));
    }
    if written && formed.kind == RecordKind::CallRequirement && state.in_loop(point.block) {
        routes.push(words::add_loop_invariant(obligation));
    }
    let mut callees = values
        .iter()
        .filter_map(|value| written_callee(walk, state, *value))
        .collect::<Vec<_>>();
    callees.dedup();
    for callee in callees {
        routes.push(words::add_callee_ensures(&callee, obligation));
    }
    if routes.is_empty() {
        routes.push(words::change_what_reaches(construct, obligation));
    }
    Ok(routes)
}

/// The text of a range clause's goal, or of `atom`, a condition of one of
/// its endpoints: as the clause writes it, and at a call with the arguments
/// in the place of the callee's parameters [REL-3].
fn clause_text(walk: &Walk<'_>, state: &State<'_>, formed: &Formed, atom: Option<&str>) -> String {
    let Some(text) = atom.or(formed.clause.as_deref()) else {
        return described("the range clause of the contract");
    };
    if formed.kind != RecordKind::CallRequirement {
        return text.to_owned();
    }
    let guarded = formed.guarded.and_then(|(block, index)| {
        let form = state.form();
        let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. }) =
            form.blocks.get(block)?.instructions.get(index)?
        else {
            return None;
        };
        let contract = walk.context.contracts.requirement(call.callee, formed.relation.as_ref()?)?;
        let written = node_text(walk, state, form.analysis.nodes.get(call.site.index())?)?;
        Some(range_text::at_call(text, &contract.definitions, &written))
    });
    guarded.unwrap_or_else(|| described("the callee's range clause"))
}

/// Whether `value` is computed from the parameters' entry values alone.
fn entry_held(state: &State<'_>, value: ValueId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match state.node(value) {
        Node::Entry { .. } | Node::Constant(_) | Node::ConstGeneric(_) | Node::DerivedConst(_) => true,
        Node::Operation { operands, .. } => operands.iter().all(|operand| entry_held(state, *operand, depth + 1)),
        _ => false,
    }
}

/// The name of the function whose call gave `value`, where a call did.
fn call_result_callee(walk: &Walk<'_>, state: &State<'_>, value: ValueId) -> Option<String> {
    walk.context.names.functions.get(&call_result_function(state, value)?).cloned()
}

/// That function's name where a repair can change its contract: the build
/// supplies no definition of it [SCOPE-3].
fn written_callee(walk: &Walk<'_>, state: &State<'_>, value: ValueId) -> Option<String> {
    let supplied = walk.context.names.supplied.contains(&call_result_function(state, value)?);
    if supplied { None } else { call_result_callee(walk, state, value) }
}

/// The function whose call gave `value`, where a call did.
fn call_result_function(state: &State<'_>, value: ValueId) -> Option<FunctionId> {
    let Node::Opaque(result) = state.node(value) else {
        return None;
    };
    let (block, Some(index)) = state.definition(*result)? else {
        return None;
    };
    match state.form().blocks.get(block)?.instructions.get(index)? {
        IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => Some(call.callee),
        IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { start, .. }) => {
            super::contracts::started(state, *start).map(|(_, call)| call.callee)
        }
        _ => None,
    }
}

/// The source text of the node at `path` of the function.
fn node_text(walk: &Walk<'_>, state: &State<'_>, path: &NodePath) -> Option<String> {
    let index = state.form().analysis.nodes.iter().position(|node| node == path)?;
    walk.context.names.nodes.get(index).cloned().flatten()
}

/// Whether a read of `place` carries its own source node: a measure read and
/// a named constant's read carry the node of the expression around them.
pub(crate) fn has_own_node(state: &State<'_>, place: IrPlaceId) -> bool {
    let form = state.form();
    let Some(place) = form.analysis.places.get(place.index()) else {
        return false;
    };
    let constant = form.analysis.roots.get(place.base.index()).is_some_and(|root| {
        matches!(
            root.key,
            crate::ir::IrRootKey::Storage(crate::semantic::CheckedPlaceRoot::Constant(_))
        )
    });
    !constant && !matches!(place.steps.last(), Some(crate::ir::IrStep::Measure(_)))
}

/// The integer type of the first of `values` the state types as an integer.
fn integer_type_of(state: &State<'_>, values: impl IntoIterator<Item = ValueId>) -> Option<IntegerType> {
    values.into_iter().find_map(|value| match state.type_of(value) {
        Some(CheckedType::Integer(ty)) => Some(ty),
        _ => None,
    })
}

/// `value` as a literal of `ty`, where `ty` holds it, and otherwise
/// described in words (decision `normalized-constants-are-source-literals`).
fn literal(ty: Option<IntegerType>, value: &Num) -> String {
    match ty.map(|ty| (ty, integer_range(ty))) {
        Some((ty, (least, greatest)))
            if value.small().is_some_and(|value| (least..=greatest).contains(&value)) =>
        {
            format!("{value}_{}", suffix(ty))
        }
        _ => described(&format!("the integer {value}")),
    }
}

/// The spelling of an integer type in a literal's suffix [TYPE-12].
const fn suffix(ty: IntegerType) -> &'static str {
    match ty {
        IntegerType::I8 => "i8",
        IntegerType::I16 => "i16",
        IntegerType::I32 => "i32",
        IntegerType::I64 => "i64",
        IntegerType::U8 => "u8",
        IntegerType::U16 => "u16",
        IntegerType::U32 => "u32",
        IntegerType::U64 => "u64",
    }
}

/// `value` at `point`, as the writer would write it: the source text of the
/// read or operation that gave it, while every place that text reads still
/// holds what it held there; a nonnegative integer constant as its literal;
/// a value only the relation judged there reads by the text of that read; any
/// other value described in words.
pub(crate) fn spell(walk: &Walk<'_>, state: &mut State<'_>, point: Point, value: ValueId) -> Result<String, StateFailure> {
    if let Some(text) = walk.spelled.get(&(value, point)) {
        return Ok(text.clone());
    }
    if let Some(text) = current_text(walk, state, point, value, 0)? {
        return Ok(text);
    }
    if let (Some(IrOperation::Constant(IrConstant::Integer { bits, .. })), Some(CheckedType::Integer(ty))) =
        (state.row(value), state.type_of(value))
    {
        let integer = integer_value(ty, *bits);
        if integer >= 0 {
            return Ok(format!("{integer}_{}", suffix(ty)));
        }
    }
    if let Some(named) = walk.named.get(&(value, point)) {
        return Ok(named.clone());
    }
    Ok(described(&description(walk, state, value)))
}

/// Keeps the text of each of `reads`, a relation's as written, for the value
/// it names at `point`, and for the one it names where the body is entered.
/// An invariant and a postcondition read places no instruction of the body
/// need read, so [`spell`] takes the text from here for a value nothing in
/// the body gives a spelling [DIAG-1].
pub(crate) fn name_reads(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    reads: &[(Read, String)],
) -> Result<(), StateFailure> {
    for (read, text) in reads {
        // The text names the present state at each of the two points, where
        // a postcondition's read may be of another version.
        let read = Read {
            version: Version::AtPoint,
            ..read.clone()
        };
        let entry = entry_point(state).filter(|_| !matches!(read.root, Root::Local(_)));
        for at in std::iter::once(point).chain(entry) {
            if let Some(value) = (Binder::Body { at, results: None }).resolve(state, &read)? {
                walk.named.entry((value, at)).or_insert_with(|| text.clone());
            }
        }
    }
    Ok(())
}

/// The point where the body is entered, once every parameter has its entry
/// content: the state a requirement of the function reads.
pub(crate) fn entry_point(state: &State<'_>) -> Option<Point> {
    let block = *state.order().first()?;
    let index = state
        .form()
        .blocks
        .get(block)?
        .instructions
        .iter()
        .rposition(|instruction| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { .. }))
        })
        .map_or(0, |last| last + 1);
    Some(Point { block: IrBlockId::from_index(block)?, index })
}

/// `relation` as a requirement of the function writes it, each value by a
/// text that names it where the body is entered; `None` where a value has no
/// such text, so that no requirement can state the relation.
fn required(walk: &Walk<'_>, state: &mut State<'_>, relation: &Relation<ValueId>) -> Result<Option<String>, StateFailure> {
    let Some(entry) = entry_point(state) else {
        return Ok(None);
    };
    let text = spell_relation(walk, state, entry, relation)?;
    Ok((!text.contains(DESCRIBED_OPEN)).then_some(text))
}

/// The source text that gave `value`, where it still names it at `point`.
fn current_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    depth: usize,
) -> Result<Option<String>, StateFailure> {
    if depth > 16 {
        return Ok(None);
    }
    let origins = walk.origins.get(&value).cloned().unwrap_or_default();
    for origin in origins.into_iter().rev() {
        if let Some(text) = origin_text(walk, state, point, origin, depth)? {
            return Ok(Some(text));
        }
    }
    Ok(None)
}

/// The source text of one origin of a value, where it still names the
/// value at `point`.
fn origin_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    origin: Origin,
    depth: usize,
) -> Result<Option<String>, StateFailure> {
    let Some(text) = walk.context.names.nodes.get(origin.node.index()).cloned().flatten() else {
        return Ok(None);
    };
    let value = state.class(origin.result)?;
    let current = match origin.place {
        Some(place) => {
            state.place_value(point, place)? == Some(value) && place_named(walk, state, point, place, usize::MAX, depth)?
        }
        None => {
            let operands = state
                .form()
                .blocks
                .get(origin.point.block.index())
                .and_then(|block| block.instructions.get(origin.point.index))
                .map(|instruction| match instruction {
                    IrInstruction::Define { operation, .. } => operation.operands(),
                    _ => Vec::new(),
                })
                .unwrap_or_default();
            let mut current = true;
            for operand in operands {
                if !operand_named(walk, state, point, operand, depth + 1)? {
                    current = false;
                    break;
                }
            }
            current
        }
    };
    Ok(current.then_some(text))
}

/// Whether the text that wrote `operand` still names its value at `point`:
/// the text of the operand's own read where it has one, as another read's
/// that gave the same value is not what is written there.
fn operand_named(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    operand: IrValueId,
    depth: usize,
) -> Result<bool, StateFailure> {
    if depth > 16 {
        return Ok(false);
    }
    let value = state.class(operand)?;
    let Some(origins) = walk.origins.get(&value) else {
        return Ok(true);
    };
    match origins.iter().find(|origin| origin.result == operand) {
        Some(own) => Ok(origin_text(walk, state, point, *own, depth)?.is_some()),
        None => Ok(current_text(walk, state, point, value, depth)?.is_some()),
    }
}

/// Whether each subscript and range endpoint written in the first `keep`
/// steps of `place` still names its value at `point`.
pub(crate) fn place_named(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    keep: usize,
    depth: usize,
) -> Result<bool, StateFailure> {
    let steps = state.form().analysis.places.get(place.index()).map_or(&[][..], |place| &place.steps);
    let mut offsets = Vec::new();
    for step in steps.iter().take(keep) {
        match step {
            IrStep::Index { offset, .. } | IrStep::Page(offset) => offsets.push(*offset),
            IrStep::Range { start, end } => offsets.extend([*start, *end]),
            _ => {}
        }
    }
    for offset in offsets {
        if !operand_named(walk, state, point, offset, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Words for a value with no source spelling at the point.
fn description(walk: &Walk<'_>, state: &State<'_>, value: ValueId) -> String {
    if let Some(origin) = walk.origins.get(&value).and_then(|origins| origins.first())
        && let Some(Some(text)) = walk.context.names.nodes.get(origin.node.index())
    {
        return format!("the value {text} held before a later write");
    }
    if let (Some(IrOperation::Constant(IrConstant::Integer { bits, .. })), Some(CheckedType::Integer(ty))) =
        (state.row(value), state.type_of(value))
    {
        return format!("the integer {}", integer_value(ty, *bits));
    }
    match state.node(value) {
        Node::Constant(constant) => format!("the integer {constant}"),
        Node::ConstGeneric(_) => "a const generic of the function".to_owned(),
        Node::DerivedConst(_) => "a const expression over the function's const generics".to_owned(),
        Node::Entry { .. } => "a value a parameter held at entry".to_owned(),
        Node::Opaque(_) => match call_result_callee(walk, state, value) {
            Some(callee) => format!("the result of a call to {callee}"),
            None => "a value the program computes".to_owned(),
        },
        Node::Leaf { .. } | Node::Fresh { .. } => "a value a call or a write left in storage".to_owned(),
        Node::Header { .. } => "the value a loop iteration starts with".to_owned(),
        Node::Target { .. } => "a part of the place a loop-carried reference names".to_owned(),
        Node::Select { .. } => "the value the branch taken gives".to_owned(),
        Node::Cond { conditions, .. }
            if conditions.iter().any(|condition| {
                matches!(condition, Condition::Taken { .. })
                    || condition
                        .operands()
                        .into_iter()
                        .any(|operand| matches!(state.node(operand), Node::Target { .. }))
            }) =>
        {
            "the value at the place a reference names".to_owned()
        }
        Node::Cond { .. } => "the value a storage row hands over".to_owned(),
        Node::Sum { .. } => "the slot an element is at".to_owned(),
        Node::Operation { .. } => "the result of an operation the program applies".to_owned(),
        Node::Construct { .. } => "a value the program builds".to_owned(),
        Node::Sub { .. } => "a part of a value the program computes".to_owned(),
        Node::Unspecified => "a subscript of unknown value".to_owned(),
        Node::Iteration(_) => "an iteration's binder".to_owned(),
        Node::InIteration { .. } => "a value one iteration computes".to_owned(),
        Node::Binder(_) => "a range clause's bound variable".to_owned(),
        #[cfg(test)]
        Node::WaitParameter(index) => format!("wait parameter {index}"),
    }
}

/// A relation over values, as its source would spell it [REL-1].
pub(crate) fn spell_relation(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<ValueId>,
) -> Result<String, StateFailure> {
    Ok(match relation {
        Relation::True => described("a relation that always holds"),
        Relation::False => described("a relation that never holds"),
        Relation::Not(inner) => format!("bnot({})", spell_relation(walk, state, point, inner)?),
        Relation::And(parts) | Relation::Or(parts) => {
            let row = if matches!(relation, Relation::And(_)) { "band" } else { "bor" };
            let mut spelled = Vec::with_capacity(parts.len());
            for part in parts {
                spelled.push(spell_relation(walk, state, point, part)?);
            }
            spelled
                .into_iter()
                .reduce(|left, right| format!("{row}({left}, {right})"))
                .unwrap_or_default()
        }
        Relation::Atom(Atom::Compare(atom)) => {
            let mut left = Vec::new();
            let mut right = Vec::new();
            for (value, coefficient) in atom.terms() {
                let side = if coefficient.is_positive() { &mut left } else { &mut right };
                side.push((*value, coefficient.abs()));
            }
            let constant = atom.constant();
            let (op, constant) = match atom.op() {
                CompareOp::Le if *constant == Num::ONE => ("<", &Num::ZERO),
                CompareOp::Le => ("<=", constant),
                CompareOp::Eq => ("==", constant),
                CompareOp::Ne => ("!=", constant),
            };
            let ty = integer_type_of(state, atom.terms().iter().map(|(value, _)| *value));
            let (left_constant, right_constant) = if constant.is_negative() {
                (Num::ZERO, constant.neg())
            } else {
                (constant.clone(), Num::ZERO)
            };
            let left = spell_side(walk, state, point, &left, &left_constant, ty)?;
            let right = spell_side(walk, state, point, &right, &right_constant, ty)?;
            format!("{left} {op} {right}")
        }
        Relation::Atom(Atom::Domain(atom)) => spell_domain(walk, state, point, atom)?,
    })
}

/// One side of a comparison of values of `ty`: its terms, then its
/// constant, zero if empty.
fn spell_side(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    terms: &[(ValueId, Num)],
    constant: &Num,
    ty: Option<IntegerType>,
) -> Result<String, StateFailure> {
    let mut parts = Vec::new();
    for (value, coefficient) in terms {
        let spelled = spell(walk, state, point, *value)?;
        parts.push(if *coefficient == Num::ONE {
            spelled
        } else {
            format!("{} * {}", literal(ty, coefficient), grouped(spelled))
        });
    }
    if !constant.is_zero() || parts.is_empty() {
        parts.push(literal(ty, constant));
    }
    Ok(parts.join(" + "))
}

/// `text`, a value's spelling, as one factor of a larger expression: in
/// parentheses where an operator is written outside every bracket of it
/// [REL-2], as is, where it is one read, literal, call or description.
pub(super) fn grouped(text: String) -> String {
    let mut closers = Vec::new();
    let mut characters = text.chars().peekable();
    let mut composite = false;
    while let Some(character) = characters.next() {
        match character {
            '(' => closers.push(')'),
            '[' => closers.push(']'),
            '{' => closers.push('}'),
            DESCRIBED_OPEN => closers.push(DESCRIBED_CLOSE),
            // A turbofish's `::<` opens its type arguments.
            ':' if characters.peek() == Some(&':') => {
                characters.next();
                if characters.peek() == Some(&'<') {
                    characters.next();
                    closers.push('>');
                }
            }
            ' ' if closers.is_empty() => composite = true,
            _ if closers.last() == Some(&character) => {
                closers.pop();
            }
            _ => {}
        }
    }
    if composite { format!("({text})") } else { text }
}

/// The source spelling of a conversion's source or destination type
/// [TYPE-12], or words for a type parameter, whose name the walk does not
/// keep.
fn type_spelling(ty: &CheckedType) -> String {
    match ty {
        CheckedType::Integer(ty) => suffix(*ty).to_owned(),
        CheckedType::Float(FloatType::F32) => "f32".to_owned(),
        CheckedType::Float(FloatType::F64) => "f64".to_owned(),
        _ => described("a numeric type parameter"),
    }
}

/// An affine operand of a domain atom, its constant a literal of the type
/// of its terms, or of `row_type` where it has none.
fn spell_linear(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    linear: &Linear<ValueId>,
    row_type: Option<IntegerType>,
) -> Result<String, StateFailure> {
    let ty = integer_type_of(state, linear.terms.iter().map(|(value, _)| *value)).or(row_type);
    let mut text = String::new();
    for (value, coefficient) in &linear.terms {
        let spelled = spell(walk, state, point, *value)?;
        let negative = coefficient.is_negative();
        let term = match (coefficient.is_one_or_minus_one(), negative) {
            (true, false) => spelled,
            (true, true) => grouped(spelled),
            _ => format!("{} * {}", literal(ty, &coefficient.abs()), grouped(spelled)),
        };
        text = match (text.is_empty(), negative) {
            (true, false) => term,
            (true, true) => format!("{} - {term}", literal(ty, &Num::ZERO)),
            (false, false) => format!("{text} + {term}"),
            (false, true) => format!("{text} - {term}"),
        };
    }
    let constant = &linear.constant;
    Ok(if text.is_empty() {
        literal(ty, constant)
    } else if constant.is_zero() {
        text
    } else if constant.is_positive() {
        format!("{text} + {}", literal(ty, constant))
    } else {
        format!("{text} - {}", literal(ty, &constant.neg()))
    })
}

/// A domain atom: a binary row written between its operands, any other
/// applied to them.
fn spell_domain(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    atom: &DomainAtom<ValueId>,
) -> Result<String, StateFailure> {
    let row_type = match atom.row.types.first() {
        Some(CheckedType::Integer(ty)) => Some(*ty),
        _ => None,
    };
    let mut operands = Vec::with_capacity(atom.operands.len());
    for operand in &atom.operands {
        operands.push(spell_linear(walk, state, point, operand, row_type)?);
    }
    let family = atom.row.family;
    let infix = family.starts_with(['+', '-', '*', '/', '%']);
    let spelled = match (operands.as_slice(), atom.row.types.as_slice()) {
        ([left, right], _) if infix => format!("{} {family} {}", grouped(left.clone()), grouped(right.clone())),
        // A conversion row names its source and destination [OP-17].
        (_, [source, destination]) if family.starts_with("cvt") => format!(
            "{family}::<{}, {}>({})",
            type_spelling(source),
            type_spelling(destination),
            operands.join(", ")
        ),
        _ => format!("{family}({})", operands.join(", ")),
    };
    Ok(if atom.positive {
        spelled
    } else {
        format!("bnot({spelled})")
    })
}
