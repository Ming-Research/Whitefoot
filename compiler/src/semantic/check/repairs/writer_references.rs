//! Effect roots and reference kinds explained at the writer's rejected use.

use crate::{DeclarationRole, SemanticCompilerFailure};

use super::super::{CheckContext, CheckStop, Checker, LocalBinding};

pub(in crate::semantic::check) fn by_value_effect_root(name: &str) -> String {
    format!(
        "`{name}` is a by-value parameter; an effect root is a reference parameter. Remove this effect entry: the call already records the argument's read or consumption."
    )
}

/// [EFF-1] a row's position names a parameter of another type or mode.
pub(in crate::semantic::check) fn position_parameter_type(name: &str) -> String {
    format!(
        "declare the parameter as `{name}: u64`, so that the call passes the position itself, and convert at each call an argument of another type"
    )
}

/// [EFF-1] a row's position names a reference parameter that an entry of the
/// same row is rooted at, so that parameter stays a reference.
pub(in crate::semantic::check) fn position_at_a_root(name: &str) -> String {
    format!(
        "`{name}` is the root of an entry of this row and stays a reference parameter: add a value parameter of type `u64` for the position, name it in place of this `{name}` in the row and where the body selects by it, and pass the position at each call"
    )
}

/// [EFF-1] a row's position names no parameter of the callable.
pub(in crate::semantic::check) fn position_without_a_parameter(name: &str) -> String {
    format!(
        "`{name}` is no parameter of this function: add a value parameter of type `u64` for the position, name it in the row and the body, and pass the value at each call"
    )
}

pub(in crate::semantic::check) fn array_range_argument(place: &str) -> String {
    format!(
        "pass a range reference `&{place}[0_u64..n]`, with `n <= {place}.len` proved, or `&{place}[0_u64..{place}.len]` for the whole array; extend the enclosing effect row to cover any reads through reference parameters [EFF-2]"
    )
}

/// [TYPE-7] the reference variable `name` stands where its referent is read.
pub(in crate::semantic::check) fn dereference(name: &str) -> String {
    dereference_before(name, "")
}

/// [TYPE-7] the reference variable at the base `base` of a place stands where
/// its referent is read, before the `steps` after that base.
pub(in crate::semantic::check) fn dereference_before(base: &str, steps: &str) -> String {
    let (name, inside) = base.split_at(base.find(['.', '[']).unwrap_or(base.len()));
    format!("write `{name}^{inside}{steps}`")
}

/// The referent of the reference at the base `base` of a place, whose `^`
/// stands after the base or, in an entry former, may stand inside it [MSR-3].
pub(in crate::semantic::check) fn referent(base: &str) -> String {
    match base.split_once('^') {
        Some((name, _)) => format!("{name}^)"),
        None => format!("{base}^"),
    }
}

/// [TYPE-7] `^` stands after `before`, which is no reference, and before the
/// steps `after`; `cell` says whether `before` is a `Box`.
pub(in crate::semantic::check) fn caret_on_value(before: &str, after: &str, cell: bool) -> String {
    if cell {
        format!(
            "write `{before}.inner{after}`: a Box's content is its field inner [TYPE-9], and `^` applies only to a reference"
        )
    } else {
        format!("delete the `^` and write `{before}{after}`: `^` applies only to a reference")
    }
}

/// [TYPE-7] a relation reads the run `run` whole.
pub(in crate::semantic::check) fn run_in_relation(run: &str) -> String {
    format!("read one element of the run, such as `{run}[i]`, or its length `{run}.len`")
}

/// [TYPE-7] a relation reads the pages `pages` of a paged window whole.
pub(in crate::semantic::check) fn pages_in_relation(pages: &str) -> String {
    format!(
        "read one element of a page, such as `{pages}[k][i]`, or the number of pages `{pages}.len`"
    )
}

/// [TYPE-7] `move name` stands where a copy of the referent is required.
pub(in crate::semantic::check) fn consumed_copy_reference(name: &str) -> String {
    format!("write `{name}^` in place of `move {name}`")
}

/// [TYPE-7] `move name` stands where an owned value of the non-copy type `ty`
/// is required.
pub(in crate::semantic::check) fn consumed_reference(name: &str, ty: &str) -> String {
    format!(
        "`{name}` is a reference and owns nothing to consume; write an owned value of type `{ty}` in place of `move {name}`"
    )
}

/// [TYPE-7] a destructuring names a reference; `referent` spells the place it
/// names, and `copy` says whether that place's type has copy.
pub(in crate::semantic::check) fn destructured_referent(referent: &str, copy: bool) -> String {
    if copy {
        format!("write `{referent}`")
    } else {
        format!(
            "read the fields the program needs through `{referent}`, each as `{referent}.field`, in place of this statement"
        )
    }
}

impl Checker<'_, '_> {
    /// A payload bound by a reference match has the scrutinee's reference
    /// mode [OWN-13]. This formatter reads that existing classification and
    /// does not change the missing-dereference judgment.
    pub(in crate::semantic::check) fn reference_payload_repair(
        &self,
        check_context: &CheckContext<'_>,
        local: &LocalBinding,
        place: &str,
    ) -> Result<String, CheckStop> {
        let declaration = self
            .types
            .declarations
            .resolved
            .declaration(local.declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if declaration.role() != DeclarationRole::MatchBinder
            || !self.types.is_copy_type(check_context, local.ty)?
        {
            return Ok("write `p^`".to_owned());
        }
        let name = declaration.spelling();
        let suffix = place.strip_prefix(name).unwrap_or_default();
        let mut repair = format!(
            "`{name}` is a reference because the match scrutinee is a reference; read the copy payload with `{name}^`"
        );
        if !suffix.is_empty() {
            repair.push_str(&format!("; write `{name}^{suffix}` here"));
        }
        Ok(repair)
    }
}
