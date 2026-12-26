//! Payloads explain the capability the ordinary ownership judgment found.

use super::*;

impl Checker<'_, '_> {
    /// The rule a use of `place` breaks where it is bare and its type lacks
    /// copy, or is a `move` of a copy value. Under the draft the spelling is
    /// OWN-16's; a consumption through a reference, one whose position consumes
    /// however it is written included, is also of a place rooted in no
    /// own-mode binding, which is OWN-1's, the rule defined first [DIAG-4].
    /// A window slot or an array element takes OWN-16 either way, since OWN-1
    /// forms no rejection there.
    pub(in crate::semantic::check) fn misspelled_use_rule(
        &self,
        place: NodeId,
        consumes: bool,
    ) -> Result<crate::SemanticRule, CheckStop> {
        let declarations = &self.types.declarations;
        let draft = if consumes && declarations.tree.place_has_dereference(place)? {
            crate::SemanticRule::Own1
        } else {
            crate::SemanticRule::Own16
        };
        Ok(declarations.cited(crate::SemanticRule::Own1, draft))
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::semantic::check) fn ownership_issue(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
        ty: CheckedType,
        copy: bool,
        reference: Option<CheckedMode>,
        repair: Option<String>,
    ) -> Result<SemanticIssueKind, CheckStop> {
        let binding = self.types.declarations.tree.source_spelling(place)?;
        let ty_name = self.types.checked_type_name(ty)?;
        let ty_name = if let Some(mode) = reference {
            self.types.checked_value_name(mode, ty)?
        } else {
            ty_name
        };
        let constant_noncopy =
            copy && reference.is_none() && !self.types.is_copy_type(check_context, ty)?;
        let reason = if constant_noncopy {
            format!("`{binding}` has type {ty_name}; this constant is not owned storage and cannot be consumed")
        } else if copy {
            format!("`{binding}` has type {ty_name}; every part is copy")
        } else if reference.is_some() {
            format!("`{binding}` has type {ty_name}; a reference owns no payload to consume")
        } else {
            let part = self.types.first_noncopy_part(check_context, ty)?;
            format!("`{binding}` has type {ty_name}; {part}")
        };
        if copy {
            Ok(SemanticIssueKind::MoveOfCopy {
                mechanical_fix: if constant_noncopy {
                    super::super::repairs::writer_ownership::constant().to_owned()
                } else {
                    repair.unwrap_or_else(|| {
                        super::super::repairs::writer_ownership::copy(&binding)
                    })
                },
                binding,
                ty: ty_name,
                reason,
            })
        } else {
            let repair = match ty {
                // [TYPE-9] the content never leaves its cell, so no `move`
                // is the repair, whatever place reaches it.
                CheckedType::Buffer { element } if reference.is_none() => {
                    let element = self.types.element_type(element)?;
                    let rebuilt = self.types.is_copy_type(check_context, element)?;
                    Some(super::super::repairs::writer_ownership::boxed_content(
                        &binding, rebuilt,
                    ))
                }
                CheckedType::Segments { .. } | CheckedType::Window { capacity: None, .. }
                    if reference.is_none() =>
                {
                    Some(super::super::repairs::writer_ownership::boxed_content(
                        &binding, false,
                    ))
                }
                _ => repair,
            };
            Ok(SemanticIssueKind::BareAffineUse {
                mechanical_fix: repair.unwrap_or_else(|| {
                    super::super::repairs::writer_ownership::consume(&binding)
                }),
                binding,
                ty: ty_name,
                reason,
            })
        }
    }
}

impl TypeContext<'_> {
    fn first_noncopy_part(
        &self,
        context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<String, CheckStop> {
        match ty {
            CheckedType::Nominal(id) => {
                let nominal = self.nominal(id)?;
                if nominal.nocopy || nominal.linear {
                    return Ok(format!(
                        "its type {} is declared non-copy",
                        self.checked_type_name(ty)?
                    ));
                }
                match &nominal.kind {
                    CheckedNominalKind::Struct { fields } => {
                        for field in fields {
                            if !self.is_copy_type(context, field.ty)? {
                                return Ok(format!(
                                    "its `{}` field has non-copy type {}",
                                    field.name,
                                    self.checked_type_name(field.ty)?
                                ));
                            }
                        }
                    }
                    CheckedNominalKind::Enum { variants } => {
                        for variant in variants {
                            for field in &variant.fields {
                                if !self.is_copy_type(context, field.ty)? {
                                    return Ok(format!(
                                        "its {} payload `{}` has non-copy type {}",
                                        variant.name,
                                        field.name,
                                        self.checked_type_name(field.ty)?
                                    ));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            CheckedType::Array { element, .. }
            | CheckedType::Buffer { element }
            | CheckedType::Window { element, .. }
            | CheckedType::Segments { element } => {
                let element = self.element_type(element)?;
                if !self.is_copy_type(context, element)? {
                    return Ok(format!(
                        "its element has non-copy type {}",
                        self.checked_type_name(element)?
                    ));
                }
            }
            _ => {}
        }
        Ok(format!(
            "its type {} has no copy capability",
            self.checked_type_name(ty)?
        ))
    }
}
