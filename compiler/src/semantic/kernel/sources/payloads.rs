//! The payload a rejection of a goal this block forms carries [OP-4, OP-17,
//! REL-6] and its repair [DIAG-5]. Every value a payload or a repair names
//! is spelled by [`spell`]: by the source text of the read or operation that
//! gave it while that text still names it, and otherwise described in words
//! (decisions `payloads-spell-constructs-as-written` and
//! `unwritable-values-are-described-in-words`); the repair's routes follow
//! the goal's disposition (decision `repair-routes-follow-the-goal`), in the
//! one module of repair words.

use super::Walk;
use super::super::derive::Outcome;
use super::obligations::{Formed, RecordKind};
use super::Claim;
use crate::NodePath;
use crate::diagnostic_repairs::{described, sources as words};
use crate::ir::{IrAnalysisInstruction, IrConstant, IrInstruction, IrNodeId, IrOperation, IrPlaceId, IrValueId};
use crate::semantic::entailment::integer_value;
use crate::semantic::kernel::relation::{Atom, CompareOp, DomainAtom, Linear, Relation};
use crate::semantic::kernel::state::facts::relation_keys;
use crate::semantic::kernel::state::values::{Node, ValueId};
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedType, IntegerType};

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
}

/// What a rejection of a goal carries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Payload {
    pub(crate) rule: &'static str,
    /// The construct that poses the goal, as written.
    pub(crate) construct: String,
    /// The obligation: the goal's relation, spelled.
    pub(crate) obligation: String,
    pub(crate) disposition: Disposition,
    /// The clause, as written, for a contract's goal [REL-6].
    pub(crate) clause: Option<String>,
    /// The repair's alternatives [DIAG-5].
    pub(crate) repairs: Vec<String>,
}

/// The payload of `formed`'s rejection, where `outcome` does not prove it.
pub(crate) fn payload(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    outcome: &Outcome,
) -> Result<Option<Payload>, StateFailure> {
    let disposition = match outcome {
        Outcome::Proved => return Ok(None),
        Outcome::Refuted => Disposition::Refuted,
        Outcome::Open { .. } | Outcome::OverCeiling(_) => Disposition::Unproved,
    };
    let rule = match formed.kind {
        RecordKind::Bounds => "OP-4",
        RecordKind::IntegerDomain | RecordKind::ConversionDomain => "OP-17",
        RecordKind::RangeFormation(_) => "REF-4",
        RecordKind::CallRequirement | RecordKind::Postcondition | RecordKind::Other => "REL-6",
    };
    let construct = formed
        .site
        .as_ref()
        .and_then(|site| node_text(walk, state, site))
        .unwrap_or_else(|| described("the construct that owes the goal"));
    let obligation = match &formed.goal.claim {
        Claim::Relation(relation) => spell_relation(walk, state, point, relation)?,
        Claim::Clause { .. } => formed
            .clause
            .clone()
            .unwrap_or_else(|| described("the range clause of the contract")),
    };
    let repairs = match disposition {
        Disposition::Refuted => vec![words::change_what_reaches(&construct, &obligation)],
        Disposition::Unproved => routes(walk, state, point, formed, &construct, &obligation),
    };
    Ok(Some(Payload {
        rule,
        construct,
        obligation,
        disposition,
        clause: formed.clause.clone(),
        repairs,
    }))
}

/// The routes an unproved goal's repair offers: a guard always; a
/// requirement where every value it reads is a parameter's entry value; a
/// loop invariant inside a loop; a callee's `ensures` for each call result
/// it reads.
fn routes(
    walk: &Walk<'_>,
    state: &State<'_>,
    point: Point,
    formed: &Formed,
    construct: &str,
    obligation: &str,
) -> Vec<String> {
    let mut routes = Vec::new();
    let values = match &formed.goal.claim {
        Claim::Relation(relation) => {
            let mut values = Vec::new();
            relation_keys(relation, &mut values);
            values
        }
        Claim::Clause { roots, .. } => roots.iter().map(|(_, value)| *value).collect(),
    };
    if !values.is_empty() && values.iter().all(|value| entry_held(state, *value, 0)) {
        routes.push(words::add_requirement(obligation));
    }
    if state.in_loop(point.block) {
        routes.push(words::add_loop_invariant(obligation));
    }
    let mut callees = values
        .iter()
        .filter_map(|value| call_result_callee(walk, state, *value))
        .collect::<Vec<_>>();
    callees.dedup();
    for callee in callees {
        routes.push(words::add_callee_ensures(&callee, obligation));
    }
    routes.push(words::add_guard(construct, obligation));
    routes
}

/// Whether `value` is computed from the parameters' entry values alone.
fn entry_held(state: &State<'_>, value: ValueId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match state.node(value) {
        Node::Entry { .. } | Node::Constant(_) => true,
        Node::Operation { operands, .. } => operands.iter().all(|operand| entry_held(state, *operand, depth + 1)),
        _ => false,
    }
}

/// The name of the function whose call gave `value`, where a call did.
fn call_result_callee(walk: &Walk<'_>, state: &State<'_>, value: ValueId) -> Option<String> {
    let Node::Opaque(result) = state.node(value) else {
        return None;
    };
    let (block, Some(index)) = state.definition(*result)? else {
        return None;
    };
    match state.form().blocks.get(block)?.instructions.get(index)? {
        IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
            walk.context.names.functions.get(&call.callee).cloned()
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
/// any other value described in words.
pub(crate) fn spell(walk: &Walk<'_>, state: &mut State<'_>, point: Point, value: ValueId) -> Result<String, StateFailure> {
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
    Ok(described(&description(walk, state, value)))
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
        Some(place) => state.place_value(point, place)? == Some(value),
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
                let operand = state.class(operand)?;
                if walk.origins.contains_key(&operand)
                    && current_text(walk, state, point, operand, depth + 1)?.is_none()
                {
                    current = false;
                    break;
                }
            }
            current
        }
    };
    Ok(current.then_some(text))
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
        Node::Entry { .. } => "a value a parameter held at entry".to_owned(),
        Node::Opaque(_) => match call_result_callee(walk, state, value) {
            Some(callee) => format!("the result of a call to {callee}"),
            None => "a value the program computes".to_owned(),
        },
        Node::Leaf { .. } | Node::Fresh { .. } => "a value a call or a write left in storage".to_owned(),
        Node::Header { .. } => "the value a loop iteration starts with".to_owned(),
        Node::Select { .. } => "the value the branch taken gives".to_owned(),
        Node::Cond { .. } => "the value a storage row hands over".to_owned(),
        Node::Offset { .. } => "a length a storage row moves".to_owned(),
        Node::Operation { .. } => "the result of an operation the program applies".to_owned(),
        Node::Construct { .. } => "a value the program builds".to_owned(),
        Node::Sub { .. } => "a part of a value the program computes".to_owned(),
        Node::Unspecified => "a subscript of unknown value".to_owned(),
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
                let side = if *coefficient > 0 { &mut left } else { &mut right };
                side.push((*value, coefficient.unsigned_abs()));
            }
            let constant = atom.constant();
            let (op, constant) = match atom.op() {
                CompareOp::Le if constant == 1 => ("<", 0),
                CompareOp::Le => ("<=", constant),
                CompareOp::Eq => ("==", constant),
                CompareOp::Ne => ("!=", constant),
            };
            let left_constant = if constant > 0 { constant.unsigned_abs() } else { 0 };
            let right_constant = if constant < 0 { constant.unsigned_abs() } else { 0 };
            let left = spell_side(walk, state, point, &left, left_constant)?;
            let right = spell_side(walk, state, point, &right, right_constant)?;
            format!("{left} {op} {right}")
        }
        Relation::Atom(Atom::Domain(atom)) => spell_domain(walk, state, point, atom)?,
    })
}

/// One side of a comparison: its terms, then its constant, `0` if empty.
fn spell_side(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    terms: &[(ValueId, u128)],
    constant: u128,
) -> Result<String, StateFailure> {
    let mut parts = Vec::new();
    for (value, coefficient) in terms {
        let spelled = spell(walk, state, point, *value)?;
        parts.push(if *coefficient == 1 {
            spelled
        } else {
            format!("{coefficient} * {spelled}")
        });
    }
    if constant != 0 || parts.is_empty() {
        parts.push(constant.to_string());
    }
    Ok(parts.join(" + "))
}

/// An affine operand of a domain atom.
fn spell_linear(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    linear: &Linear<ValueId>,
) -> Result<String, StateFailure> {
    let mut text = String::new();
    for (value, coefficient) in &linear.terms {
        let spelled = spell(walk, state, point, *value)?;
        let magnitude = coefficient.unsigned_abs();
        let term = if magnitude == 1 {
            spelled
        } else {
            format!("{magnitude} * {spelled}")
        };
        text = match (text.is_empty(), *coefficient < 0) {
            (true, false) => term,
            (true, true) => format!("0 - {term}"),
            (false, false) => format!("{text} + {term}"),
            (false, true) => format!("{text} - {term}"),
        };
    }
    let constant = linear.constant;
    Ok(match (text.is_empty(), constant) {
        (true, _) => constant.to_string(),
        (false, 0) => text,
        (false, constant) if constant > 0 => format!("{text} + {constant}"),
        (false, constant) => format!("{text} - {}", constant.unsigned_abs()),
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
    let mut operands = Vec::with_capacity(atom.operands.len());
    for operand in &atom.operands {
        operands.push(spell_linear(walk, state, point, operand)?);
    }
    let family = atom.row.family;
    let infix = family.starts_with(['+', '-', '*', '/', '%']);
    let spelled = match operands.as_slice() {
        [left, right] if infix => format!("{left} {family} {right}"),
        _ => format!("{family}({})", operands.join(", ")),
    };
    Ok(if atom.positive {
        spelled
    } else {
        format!("bnot({spelled})")
    })
}
