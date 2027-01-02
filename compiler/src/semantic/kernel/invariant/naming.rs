//! [DIAG-1, REL-6] The text of a carried invariant's instance: the invariant
//! as its type declares it, written over the value the site owes it of, by
//! the name that value has there: a call's argument, the value a `return`
//! names, a written parameter's referent or the binding of an atomic
//! statement. A formed value has no name yet, so its instance is spelled from
//! the values that form it, or by the operands the construction writes where a
//! value has no spelling.

use super::super::relation::{DomainSide, Read, Root, Step, Version};
use super::super::sources::contracts::{Binder, Contract};
use super::super::sources::range_text;
use super::super::state::{Point, State, StateFailure, Types};
use super::boundary::Owed;
use super::limit::Owner;
use super::{OwnedStep, owned_parts};
use crate::semantic::model::{CheckedFunction, CheckedMode, CheckedNominalKind, CheckedType};

/// The path that names the argument `parameter` of the call `written`, or
/// its referent where the call passes a reference.
pub(super) fn argument(written: &str, parameter: u32, referent: bool) -> Option<String> {
    let (_, argument) = *range_text::arguments(written)?.get(parameter as usize)?;
    let passed = argument.strip_prefix("move ").unwrap_or(argument);
    match passed.strip_prefix('&') {
        Some(place) => path(place),
        None if referent => path(passed).map(|path| format!("{path}^")),
        None => path(passed),
    }
}

/// The path a `return` hands back as its result `ordinal`.
pub(super) fn returned(leaves: &str, ordinal: u32) -> Option<String> {
    let values = leaves
        .strip_prefix("return ")?
        .trim_end()
        .trim_end_matches(';');
    let value = *range_text::items(values).get(ordinal as usize)?;
    path(value.strip_prefix("move ").unwrap_or(value)).filter(|path| path != "unit")
}

/// The state the atomic statement `written` holds by its target `target`, by
/// that target's binding [SHARE-2].
pub(super) fn held(written: &str, target: u32) -> Option<String> {
    let targets = range_text::items(written.strip_prefix("atomic ")?);
    let (name, _) = targets.get(target as usize)?.split_once(" = ")?;
    path(name).map(|name| format!("{name}^"))
}

fn path(text: &str) -> Option<String> {
    range_text::is_path(text).then(|| text.to_owned())
}

/// The referent of the reference parameter `parameter` of `function` at
/// `end`, where the parameter still names the object it named at entry.
pub(super) fn referent(
    state: &mut State<'_>,
    function: &CheckedFunction,
    parameter: u32,
    end: Point,
) -> Result<Option<String>, StateFailure> {
    let Some(declared) = function
        .parameters
        .get(parameter as usize)
        .filter(|declared| declared.mode != CheckedMode::Own)
    else {
        return Ok(None);
    };
    let read = |root: Root, version: Version| Read {
        root,
        steps: vec![Step::Referent],
        version,
        domain: DomainSide::HoldsWhereDefined,
    };
    let binder = Binder::Body {
        at: end,
        results: None,
    };
    let named = binder.resolve(
        state,
        &read(Root::Local(declared.binding), Version::AtPoint),
    )?;
    let owed = binder.resolve(state, &read(Root::Parameter(parameter), Version::Exit))?;
    Ok((named.is_some() && named == owed).then(|| format!("{}^", declared.name)))
}

/// `owed`'s invariant over the value of `owner` that `construct` writes the
/// construction of: a part's over the operand that gives it, and the type's own
/// with each field it reads as the operand written for it. `None` where the
/// node writes no construction, as a `propagate` that forms its result.
pub(super) fn formed(
    types: Types<'_>,
    owed: &Owed,
    owner: Owner,
    construct: &str,
) -> Option<String> {
    let Owner::Value(CheckedType::Nominal(nominal)) = owner else {
        return None;
    };
    let kind = &types.nominals.get(nominal.0 as usize)?.kind;
    let operands = range_text::arguments(construct)?;
    let operand = |field: &str| {
        operands
            .iter()
            .find(|(label, _)| *label == field)
            .map(|(_, text)| *text)
    };
    let invariant = &owed.carried.invariant;
    let Some((first, rest)) = owed.identity.path.split_first() else {
        return own(invariant, &operands);
    };
    let step = owned(first)?;
    // `V.f` for a payload field, which the construction labels `f`.
    let name = member(kind, step)?;
    let label = name.rsplit('.').next()?;
    let given = operand(label)?;
    let carrier = path(given.strip_prefix("move ").unwrap_or(given))?;
    let part = owned_parts(owner, types)
        .into_iter()
        .find(|(own, _)| *own == step)?
        .1;
    instance(types, invariant, rest, part, &carrier)
}

/// `invariant`, declared by the type a construction with `operands`, each with
/// its label, forms a value of: with each field it reads as the operand
/// written for it; `None` where it reads the value whole.
pub(super) fn own(invariant: &Contract, operands: &[(&str, &str)]) -> Option<String> {
    let declared = invariant
        .reads
        .iter()
        .find(|(read, _)| read.root == Root::Parameter(0))?;
    let binder = *range_text::free_names(&declared.1).first()?;
    let operand = |field: &str| {
        operands
            .iter()
            .find(|(label, _)| *label == field)
            .map(|(_, text)| *text)
    };
    range_text::over_fields(&invariant.spelling, &invariant.names, binder, &operand)
}

/// The owned-part step a carried invariant's path takes.
const fn owned(step: &Step) -> Option<OwnedStep> {
    match step {
        Step::Field(field) => Some(OwnedStep::Field(*field)),
        Step::Payload { variant, field } => Some(OwnedStep::Payload {
            variant: *variant,
            field: *field,
        }),
        Step::Index(_) => Some(OwnedStep::Subscript),
        _ => None,
    }
}

/// `invariant`, declared by the part at `steps` below `owner`, over the
/// value `carrier` names; `None` where no relation of the source states
/// it: the path to its part takes a subscript whose range no length gives, or
/// adds one to a range clause's own bound variable.
pub(super) fn instance(
    types: Types<'_>,
    invariant: &Contract,
    steps: &[Step],
    mut owner: Owner,
    carrier: &str,
) -> Option<String> {
    let declared = invariant
        .reads
        .iter()
        .find(|(read, _)| read.root == Root::Parameter(0))?;
    let binder = *range_text::free_names(&declared.1).first()?;
    // A run formed at a call is its base's elements between its ends.
    let (carrier, ends) = match owner {
        Owner::Run(_) => {
            between(carrier).map_or((carrier, None), |(base, ends)| (base, Some(ends)))
        }
        Owner::Value(_) => (carrier, None),
    };
    let mut part = carrier.to_owned();
    let mut range = None;
    for step in steps {
        let step = owned(step)?;
        match step {
            OwnedStep::Subscript => {
                if range.is_some() || invariant.range || !counted(owner) {
                    return None;
                }
                let bound = bound_name(carrier);
                range = Some(match ends {
                    Some(ends) => format!("{bound} in {ends}"),
                    None => format!("{bound} in 0_u64..{part}.len"),
                });
                part.push_str(&format!("[{bound}]"));
            }
            step => {
                let Owner::Value(CheckedType::Nominal(nominal)) = owner else {
                    return None;
                };
                part.push('.');
                part.push_str(&member(
                    &types.nominals.get(nominal.0 as usize)?.kind,
                    step,
                )?);
            }
        }
        owner = owned_parts(owner, types)
            .into_iter()
            .find(|(own, _)| *own == step)?
            .1;
    }
    // The binder is the part's value. Written after `&`, the part is read as
    // the place it names, whatever subscripts and fields select it.
    let part = format!("&{part}");
    let relation = range_text::at_call(&invariant.spelling, &invariant.names, &[(binder, &part)]).0;
    Some(match range {
        Some(range) => format!("forall each({range}): {relation}"),
        None => relation,
    })
}

/// Whether `owner` has a `len` that ends the range of its subscripts.
const fn counted(owner: Owner) -> bool {
    matches!(
        owner,
        Owner::Run(_)
            | Owner::Value(
                CheckedType::Array { .. } | CheckedType::Buffer { .. } | CheckedType::Window { .. }
            )
    )
}

/// The base and the ends of a path whose last step is a range, `base[lo..hi]`.
fn between(path: &str) -> Option<(&str, &str)> {
    let inner = path.strip_suffix(']')?;
    let mut depth = 0_usize;
    let open = inner
        .char_indices()
        .rev()
        .find_map(|(at, symbol)| match symbol {
            ']' => {
                depth += 1;
                None
            }
            '[' if depth == 0 => Some(at),
            '[' => {
                depth -= 1;
                None
            }
            _ => None,
        })?;
    let ends = &inner[open + 1..];
    ends.contains("..").then_some((&inner[..open], ends))
}

/// A name for a subscript that `carrier` does not use.
fn bound_name(carrier: &str) -> String {
    let taken = range_text::free_names(carrier);
    let mut name = "k".to_owned();
    while taken.contains(&name.as_str()) {
        name.push_str("_inner");
    }
    name
}

/// The name of the member `step` selects of a value of `kind`.
fn member(kind: &CheckedNominalKind, step: OwnedStep) -> Option<String> {
    match (kind, step) {
        (CheckedNominalKind::Struct { fields }, OwnedStep::Field(field)) => {
            Some(fields.get(field as usize)?.name.clone())
        }
        (CheckedNominalKind::Enum { variants }, OwnedStep::Payload { variant, field }) => {
            let variant = variants.iter().find(|declared| declared.tag == variant)?;
            Some(format!(
                "{}.{}",
                variant.name,
                variant.fields.get(field as usize)?.name
            ))
        }
        (CheckedNominalKind::Box { .. }, OwnedStep::Field(0)) => Some("inner".to_owned()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{argument, between, held, returned};

    #[test]
    fn a_run_formed_at_a_call_is_its_base_between_two_ends() {
        assert_eq!(
            between("w^[0_u64..at[1_u64]]"),
            Some(("w^", "0_u64..at[1_u64]"))
        );
        assert_eq!(
            between("rows[1_u64][lo..hi]"),
            Some(("rows[1_u64]", "lo..hi"))
        );
        assert_eq!(between("segments[1_u64]"), None);
        assert_eq!(between("part^"), None);
    }

    #[test]
    fn a_site_names_the_value_it_hands_on() {
        let call = "take::<u8>(own: move w.cells[0_u64], place: &pair, held: r, made: Index(value: 1_u64))";
        assert_eq!(argument(call, 0, false).as_deref(), Some("w.cells[0_u64]"));
        assert_eq!(argument(call, 1, true).as_deref(), Some("pair"));
        assert_eq!(argument(call, 2, true).as_deref(), Some("r^"));
        assert_eq!(argument(call, 3, false), None);
        assert_eq!(argument(call, 4, false), None);
        assert_eq!(returned("return move idx;", 0).as_deref(), Some("idx"));
        assert_eq!(
            returned("return one, move other;", 1).as_deref(),
            Some("other")
        );
        assert_eq!(returned("return unit;", 0), None);
        assert_eq!(returned("return Index(value: 1_u64);", 0), None);
        assert_eq!(returned("break;", 0), None);
        assert_eq!(
            held("atomic s = &rows[i] {\n  set s^ = x;\n}", 0).as_deref(),
            Some("s^")
        );
        let two = "atomic s = &rows[i], t = &x when same(a: s^, b: t^) {\n  f(a: s^, b: t^);\n}";
        assert_eq!(held(two, 0).as_deref(), Some("s^"));
        assert_eq!(held(two, 1).as_deref(), Some("t^"));
        assert_eq!(held(two, 2), None);
    }
}
