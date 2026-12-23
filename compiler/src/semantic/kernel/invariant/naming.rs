//! [DIAG-1, REL-6] The text of a carried invariant's instance: the invariant
//! as its type declares it, written over the value the site owes it of, by
//! the name that value has there: a call's argument, the value a `return`
//! names, a written parameter's referent or the binding of an atomic
//! statement. A formed value has no name yet, so its instance is spelled from
//! the values that form it.

use super::super::relation::{DomainSide, Read, Root, Step, Version};
use super::super::sources::contracts::Binder;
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

/// The path a `return` hands back as its one value.
pub(super) fn returned(leaves: &str) -> Option<String> {
    let value = leaves.strip_prefix("return ")?.trim_end().trim_end_matches(';').trim();
    path(value.strip_prefix("move ").unwrap_or(value)).filter(|path| path != "unit")
}

/// The state the atomic statement `written` holds, by its one binding
/// [SHARE-2]; `None` for a later target, which only the active rules admit.
pub(super) fn held(written: &str, target: u32) -> Option<String> {
    let (name, _) = written.strip_prefix("atomic ")?.split_once(" = ")?;
    (target == 0).then(|| format!("{name}^"))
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
        .filter(|declared| declared.mode == CheckedMode::Reference)
    else {
        return Ok(None);
    };
    let read = |root: Root, version: Version| Read {
        root,
        steps: vec![Step::Referent],
        version,
        domain: DomainSide::HoldsWhereDefined,
    };
    let binder = Binder::Body { at: end, results: None };
    let named = binder.resolve(state, &read(Root::Local(declared.binding), Version::AtPoint))?;
    let owed = binder.resolve(state, &read(Root::Parameter(parameter), Version::Exit))?;
    Ok((named.is_some() && named == owed).then(|| format!("{}^", declared.name)))
}

/// `owed`'s invariant over the value `carrier` names, of type `ty`; `None`
/// where no relation of the source states it: the path to its part takes a
/// subscript whose range no length gives, or adds one to a range clause's own
/// bound variable.
pub(super) fn instance(types: Types<'_>, owed: &Owed, ty: CheckedType, carrier: &str) -> Option<String> {
    let invariant = &owed.carried.invariant;
    let declared = invariant.reads.iter().find(|(read, _)| read.root == Root::Parameter(0))?;
    let binder = *range_text::free_names(&declared.1).first()?;
    let mut part = carrier.to_owned();
    let mut owner = Owner::Value(ty);
    let mut range = None;
    for step in &owed.identity.path {
        let step = match step {
            Step::Field(field) => OwnedStep::Field(*field),
            Step::Payload { variant, field } => OwnedStep::Payload {
                variant: *variant,
                field: *field,
            },
            Step::Index(_) => OwnedStep::Subscript,
            _ => return None,
        };
        match step {
            OwnedStep::Subscript => {
                if range.is_some() || invariant.range || !counted(owner) {
                    return None;
                }
                let bound = bound_name(carrier);
                range = Some(format!("{bound} in 0_u64..{part}.len"));
                part.push_str(&format!("[{bound}]"));
            }
            step => {
                let Owner::Value(CheckedType::Nominal(nominal)) = owner else {
                    return None;
                };
                part.push('.');
                part.push_str(&member(&types.nominals.get(nominal.0 as usize)?.kind, step)?);
            }
        }
        owner = owned_parts(owner, types).into_iter().find(|(own, _)| *own == step)?.1;
    }
    // A holder's `^` names the value the part holds, as an argument's `&`
    // gives the referent.
    let part = format!("&{part}");
    let relation = range_text::at_call(&invariant.spelling, &invariant.names, &[(binder, &part)]);
    Some(match range {
        Some(range) => format!("forall each({range}): {relation}"),
        None => relation,
    })
}

/// Whether `owner` has a `len` that ends the range of its subscripts.
const fn counted(owner: Owner) -> bool {
    matches!(
        owner,
        Owner::Value(CheckedType::Array { .. } | CheckedType::Buffer { .. } | CheckedType::Window { .. })
    )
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
        (CheckedNominalKind::Struct { fields }, OwnedStep::Field(field)) => Some(fields.get(field as usize)?.name.clone()),
        (CheckedNominalKind::Enum { variants }, OwnedStep::Payload { variant, field }) => {
            let variant = variants.iter().find(|declared| declared.tag == variant)?;
            Some(format!("{}.{}", variant.name, variant.fields.get(field as usize)?.name))
        }
        (CheckedNominalKind::Box { .. }, OwnedStep::Field(0)) => Some("inner".to_owned()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{argument, held, returned};

    #[test]
    fn a_site_names_the_value_it_hands_on() {
        let call = "take::<u8>(own: move w.cells[0_u64], place: &pair, held: r, made: Index(value: 1_u64))";
        assert_eq!(argument(call, 0, false).as_deref(), Some("w.cells[0_u64]"));
        assert_eq!(argument(call, 1, true).as_deref(), Some("pair"));
        assert_eq!(argument(call, 2, true).as_deref(), Some("r^"));
        assert_eq!(argument(call, 3, false), None);
        assert_eq!(argument(call, 4, false), None);
        assert_eq!(returned("return move idx;").as_deref(), Some("idx"));
        assert_eq!(returned("return unit;"), None);
        assert_eq!(returned("return Index(value: 1_u64);"), None);
        assert_eq!(returned("break;"), None);
        assert_eq!(held("atomic s = &rows[i] {\n  set s^ = x;\n}", 0).as_deref(), Some("s^"));
        assert_eq!(held("atomic s = &rows[i], t = &x {\n}", 1), None);
    }
}
