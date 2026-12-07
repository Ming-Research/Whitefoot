//! The active checker's environment for the relation formation of
//! `kernel::relation` [REL-1], and the recording a compiler test reads.
//!
//! While a test records, each site of the active checker forms its relation
//! a second time through [`kernel::relation::form`] just before its own
//! formation, then records both outcomes. Nothing here runs otherwise, and
//! nothing here changes a verdict.

use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, is_generic_numeric_literal};
use crate::syntax::views::{PlaceSuffix, SyntaxView};
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
};

use super::super::entailment::integer_value;
use super::super::goal::{GoalOperation, widening_integer_conversion};
use super::super::kernel::relation::recording::{self, ContractOrigin, FormationRecord, OldOutcome, Site};
use super::super::kernel::relation::{
    CallForm, Connective, DomainSide, Env, Exact, FormationFailure, Formed, Literal, Name, Parts,
    Read, Refusal, Root, Selected, SelectedRow, StepForm, Sum, Version, form,
};
use super::super::model::{
    CheckedBooleanOperation, CheckedConst, CheckedConversionMode, CheckedIntegerErrorClass,
    CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedNumericType, CheckedType, CheckedValue,
    ConstOperation, FloatType, IntegerType, MeasureCell, WindowShape,
};
use super::expressions::calls::{conversion_mode, named_float_operation, named_integer_operation};
use super::super::postcondition::CheckedPostconditionSelector;
use super::{
    CheckContext, CheckStop, Checker, FunctionContext, FunctionSignature, LocalBinding,
    PreludeType, TypeContext,
};

/// One relation formed by the new formation, waiting for the active
/// formation's outcome.
pub(super) struct Shadow {
    site: Site,
    origin: Option<ContractOrigin>,
    home: Option<(String, String)>,
    range: bool,
    spelling: String,
    node: Option<crate::NodePath>,
    new: Result<Formed<Read>, FormationFailure>,
    elsewhere: Vec<(Site, Result<Formed<Read>, FormationFailure>)>,
}

impl Shadow {
    /// Records this relation with the active formation's outcome.
    pub(super) fn record<T>(self, old: &Result<T, CheckStop>) {
        self.record_outcome(outcome(old));
    }

    /// Records a range clause, which the active formation may leave unformed
    /// at a concrete instance.
    pub(super) fn record_optional<T>(self, old: &Result<Option<T>, CheckStop>) {
        self.record_outcome(match old {
            Ok(None) => OldOutcome::Unformed,
            other => outcome(other),
        });
    }

    fn record_outcome(self, old: OldOutcome) {
        recording::record(FormationRecord {
            site: self.site,
            origin: self.origin,
            home: self.home,
            range: self.range,
            spelling: self.spelling,
            node: self.node,
            old,
            new: self.new,
            elsewhere: self.elsewhere,
        });
    }
}

fn outcome<T>(old: &Result<T, CheckStop>) -> OldOutcome {
    match old {
        Ok(_) => OldOutcome::Formed,
        Err(CheckStop::Issue(issue)) => OldOutcome::Refused(issue.rule.id()),
        Err(_) => OldOutcome::Stopped,
    }
}

/// Records `shadow` with `old`'s outcome, where a test records.
pub(super) fn recorded<T>(shadow: Option<Shadow>, old: Result<T, CheckStop>) -> Result<T, CheckStop> {
    if let Some(shadow) = shadow {
        shadow.record(&old);
    }
    old
}

/// Records a range clause's `shadow` with `old`'s outcome.
pub(super) fn recorded_optional<T>(
    shadow: Option<Shadow>,
    old: Result<Option<T>, CheckStop>,
) -> Result<Option<T>, CheckStop> {
    if let Some(shadow) = shadow {
        shadow.record_optional(&old);
    }
    old
}

/// What the site of one relation binds.
#[derive(Clone, Copy)]
pub(super) struct RelationSite<'site> {
    pub(super) site: Site,
    pub(super) check_context: &'site CheckContext<'site>,
    /// The function the relation belongs to; a type invariant has none.
    pub(super) function: Option<&'site FunctionSignature>,
    pub(super) bindings: Option<&'site HashMap<DeclarationId, LocalBinding>>,
    /// A type invariant's binder and what it selects: the invariant is a
    /// requirement of a function whose one parameter is the binder.
    pub(super) binder: Option<(DeclarationId, Selected)>,
}

impl Checker<'_, '_> {
    /// The new formation of the relation at `node`, where a test records.
    pub(super) fn shadow_relation(&self, site: RelationSite<'_>, node: NodeId) -> Option<Shadow> {
        if !recording::active() {
            return None;
        }
        let tree = &self.types.declarations.tree;
        let range = tree.production(node).ok()? == Production::RangeClause
            || tree
                .first_child_with(node, Production::RangeClause)
                .ok()?
                .is_some();
        let formed_at = |site: &RelationSite<'_>| {
            form(
                node,
                &Environment {
                    types: &*self.types,
                    site,
                },
            )
        };
        // The same scope under every other site's environment, which
        // differs only in the versions and results it binds.
        let elsewhere = Site::ALL
            .into_iter()
            .filter(|other| *other != site.site)
            .map(|other| (other, formed_at(&RelationSite { site: other, ..site })))
            .collect();
        let home = site.function.and_then(|function| {
            match self
                .types
                .declarations
                .declaration_home(function.declaration)?
            {
                (crate::PackageKey::Standard, module) => {
                    Some((module.join("::"), function.name.clone()))
                }
                _ => None,
            }
        });
        let origin = match (site.function, tree.path(node)) {
            (Some(function), Ok(path)) => Some(ContractOrigin {
                function: function.id,
                node: path.clone(),
                route: None,
                ordinal: 0,
                result_list: function.result_list.is_some(),
            }),
            _ => None,
        };
        Some(Shadow {
            site: site.site,
            origin,
            home,
            range,
            spelling: tree.source_spelling(node).unwrap_or_default(),
            node: tree.path(node).ok().cloned(),
            new: formed_at(&site),
            elsewhere,
        })
    }
}

impl Checker<'_, '_> {
    /// The new formation of one non-range postcondition, in the context its
    /// selector gives its result names [FN-9].
    pub(super) fn shadow_postcondition(
        &self,
        context: FunctionContext<'_, '_>,
        selector: &CheckedPostconditionSelector,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<Shadow> {
        if !recording::active() {
            return None;
        }
        let records = self.types.declarations.resolved.postconditions();
        let index = records
            .iter()
            .position(|record| record.block == selector.block)?;
        let datums = Checker::postcondition_result_datums(&records[index], context.function, selector);
        let check_context = CheckContext {
            active_postcondition: Some(super::PostconditionCheckContext {
                record: index,
                result_type: selector.result_type,
            }),
            active_result_datums: &datums,
            ..*context.check_context
        };
        let tree = &self.types.declarations.tree;
        let clause = tree.node_with_path(&selector.block)?;
        let expression = tree.first_child_with(clause, Production::ClauseExpr).ok()??;
        let shadow = self.shadow_relation(
            RelationSite {
                site: Site::Ensures,
                check_context: &check_context,
                function: Some(context.function),
                bindings: Some(bindings),
                binder: None,
            },
            expression,
        )?;
        // A postcondition is keyed by its block and carries its route.
        Some(Shadow {
            origin: Some(ContractOrigin {
                function: selector.function,
                node: selector.block.clone(),
                route: selector.route,
                ordinal: selector.ordinal,
                result_list: context.function.result_list.is_some(),
            }),
            ..shadow
        })
    }
}

struct Environment<'env, 'unit> {
    types: &'env TypeContext<'unit>,
    site: &'env RelationSite<'env>,
}

/// The roles a place base's name is used in, by the site it is written at.
const VALUE_ROLES: [LexicalUseRole; 3] = [
    LexicalUseRole::PlaceBase,
    LexicalUseRole::InvariantValue,
    LexicalUseRole::ProofValue,
];

impl Environment<'_, '_> {
    fn tree_view(&self) -> &SyntaxView<'_> {
        &self.types.declarations.tree
    }

    fn symbolic(&self) -> bool {
        self.site
            .function
            .is_some_and(|function| function.substitution.is_symbolic())
    }

    fn used(&self, node: NodeId, roles: &[LexicalUseRole]) -> Option<(DeclarationId, DeclarationClass)> {
        let usage = self
            .types
            .declarations
            .use_at_roles(self.site.check_context, node, roles)
            .ok()?;
        match usage.target() {
            ResolvedTarget::Source { declaration, class } => Some((declaration, class)),
            _ => None,
        }
    }

    /// The expression a `define` abbreviates, where `declaration` is one.
    fn definition(&self, declaration: DeclarationId) -> Option<NodeId> {
        let record = self.types.declarations.resolved.declaration(declaration)?;
        if record.role() != DeclarationRole::Let {
            return None;
        }
        let tree = self.tree_view();
        let node = tree.node_with_path(record.origin().node())?;
        if tree.production(node).ok()? != Production::ContractDefine {
            return None;
        }
        tree.first_child_with(node, Production::Expr).ok()?
    }

    fn parameter_root(&self, declaration: DeclarationId) -> Option<Root> {
        let function = self.site.function?;
        let ordinal = function
            .parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)?;
        u32::try_from(ordinal).ok().map(Root::Parameter)
    }

    fn type_argument(&self, targ: NodeId) -> Option<CheckedType> {
        let tree = self.tree_view();
        let ty = tree.first_child_with(targ, Production::Type).ok()??;
        if let Some(integer) = self.types.declarations.integer_type(ty).ok()? {
            return Some(CheckedType::Integer(integer));
        }
        for (terminal, float) in [
            (FixedTerminal::F32, FloatType::F32),
            (FixedTerminal::F64, FloatType::F64),
        ] {
            if tree.has_fixed(ty, terminal).ok()? {
                return Some(CheckedType::Float(float));
            }
        }
        let (declaration, _) = self.used(ty, &[LexicalUseRole::Type, LexicalUseRole::TypeArgument])?;
        Some(
            self.site
                .function
                .and_then(|function| function.substitution.type_argument(declaration))
                .unwrap_or(CheckedType::Generic(declaration)),
        )
    }

    fn member_name(&self, token: usize) -> Option<String> {
        String::from_utf8(self.tree_view().token_bytes(token).ok()?.to_vec()).ok()
    }

    fn field(&self, ty: CheckedType, name: &str) -> Result<StepForm, Refusal> {
        let CheckedType::Nominal(nominal) = ty else {
            return Err(Refusal::NoSiteAdmits);
        };
        match &self
            .types
            .nominal(nominal)
            .map_err(|_| Refusal::NoSiteAdmits)?
            .kind
        {
            CheckedNominalKind::Box { referent, .. } if name == "inner" => {
                Ok(StepForm::Field(0, *referent))
            }
            CheckedNominalKind::Struct { fields } => fields
                .iter()
                .position(|field| field.name == name)
                .map(|ordinal| {
                    StepForm::Field(
                        u32::try_from(ordinal).unwrap_or(u32::MAX),
                        fields[ordinal].ty,
                    )
                })
                .ok_or(Refusal::Unbound),
            _ => Err(Refusal::Unbound),
        }
    }

    fn payload(&self, ty: CheckedType, variant: &str, name: &str) -> Result<StepForm, Refusal> {
        let CheckedType::Nominal(nominal) = ty else {
            return Err(Refusal::NoSiteAdmits);
        };
        let CheckedNominalKind::Enum { variants } = &self
            .types
            .nominal(nominal)
            .map_err(|_| Refusal::NoSiteAdmits)?
            .kind
        else {
            return Err(Refusal::NoSiteAdmits);
        };
        let variant = variants
            .iter()
            .find(|candidate| candidate.name == variant)
            .ok_or(Refusal::Unbound)?;
        let ordinal = variant
            .fields
            .iter()
            .position(|field| field.name == name)
            .ok_or(Refusal::Unbound)?;
        Ok(StepForm::Payload {
            variant: variant.tag,
            field: u32::try_from(ordinal).unwrap_or(u32::MAX),
            ty: variant.fields[ordinal].ty,
        })
    }

    /// The content type of a `Box`.
    fn box_content(&self, ty: CheckedType) -> Option<CheckedType> {
        let CheckedType::Nominal(nominal) = ty else {
            return None;
        };
        match self.types.nominal(nominal).ok()?.kind {
            CheckedNominalKind::Box { referent, .. } => Some(referent),
            _ => None,
        }
    }

    fn element(&self, ty: CheckedType) -> Result<Selected, Refusal> {
        let element = ty.storage_element().ok_or(Refusal::NoSiteAdmits)?;
        let element = self
            .types
            .element_type(element)
            .map_err(|_| Refusal::NoSiteAdmits)?;
        Ok(match ty {
            CheckedType::Segments { .. } => Selected::Run(element),
            _ => Selected::Value(element),
        })
    }
}

/// The key of a selected row: its spelling and the types its selection
/// fixed.
fn selected_row(row: &GoalOperation) -> Option<SelectedRow> {
    let (family, types) = match row {
        GoalOperation::Integer {
            operation,
            operand_type,
        } => (operation.spelling(), vec![*operand_type]),
        GoalOperation::Float {
            operation,
            operand_type,
        } => (operation.spelling(), vec![*operand_type]),
        GoalOperation::NumericConversion {
            mode,
            source,
            destination,
        } => (
            match mode {
                CheckedConversionMode::Exact => "cvt",
                CheckedConversionMode::Checked => "cvt.checked",
                CheckedConversionMode::Defined => "cvt.defined",
                CheckedConversionMode::Wrap => "cvt.wrap",
                CheckedConversionMode::Nearest => "cvt.nearest",
            },
            vec![source.ty(), destination.ty()],
        ),
        GoalOperation::Reinterpret {
            source,
            destination,
        } => ("reinterpret", vec![source.ty(), destination.ty()]),
        _ => return None,
    };
    Some(SelectedRow { family, types })
}

impl Environment<'_, '_> {
    /// What a selected row denotes in a relation: a domain query's atom, a
    /// conversion that keeps every value, or the application of a row
    /// [FN-8] admits in a clause.
    fn row_form(&self, row: &GoalOperation) -> Result<CallForm, Refusal> {
        match row {
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Exact,
                source,
                destination,
            } if source == destination || widening_integer_conversion(row) => {
                return Ok(CallForm::Widening(destination.ty()));
            }
            GoalOperation::Integer { operation, .. } if operation.is_defined_query() => {
                return selected_row(row).map(CallForm::Domain).ok_or(Refusal::NoSiteAdmits);
            }
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Defined,
                ..
            } => return selected_row(row).map(CallForm::Domain).ok_or(Refusal::NoSiteAdmits),
            _ => {}
        }
        if !Checker::clause_admits_row(row) {
            return Err(Refusal::NoSiteAdmits);
        }
        Ok(CallForm::Apply {
            row: selected_row(row).ok_or(Refusal::NoSiteAdmits)?,
            result: self.result_type(row)?,
        })
    }

    /// The type of a row's result at its selected types, as the active
    /// checker types the call; a checked row's `Result` is the one it
    /// interned.
    fn result_type(&self, row: &GoalOperation) -> Result<CheckedType, Refusal> {
        let checked = |ok: CheckedType, error: PreludeType| -> Result<CheckedType, Refusal> {
            let error = self
                .types
                .prelude_nominals
                .get(&error)
                .copied()
                .ok_or(Refusal::Unbound)?;
            self.types
                .prelude_nominals
                .get(&PreludeType::Result(ok, CheckedType::Nominal(error)))
                .copied()
                .map(CheckedType::Nominal)
                .ok_or(Refusal::Unbound)
        };
        match row {
            GoalOperation::Integer {
                operation,
                operand_type,
            } => match operation.checked_error() {
                Some(CheckedIntegerErrorClass::Overflow) => {
                    checked(*operand_type, PreludeType::Overflow)
                }
                Some(CheckedIntegerErrorClass::DivError) => {
                    checked(*operand_type, PreludeType::DivError)
                }
                None => operation
                    .scalar_result_type(*operand_type)
                    .ok_or(Refusal::NoSiteAdmits),
            },
            GoalOperation::Float {
                operation,
                operand_type,
            } => Ok(operation.result_type(*operand_type)),
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Checked,
                destination,
                ..
            } => checked(destination.ty(), PreludeType::NarrowError),
            GoalOperation::NumericConversion { destination, .. }
            | GoalOperation::Reinterpret { destination, .. } => Ok(destination.ty()),
            _ => Err(Refusal::NoSiteAdmits),
        }
    }

    /// The value of a const argument of type `ty` at this instance, as an
    /// affine sum over the const generics it names. A derived argument, such
    /// as `M + 1` passed on by a generic caller, is formed from the symbolic
    /// const operation the checker interned for it; a product of two
    /// symbolic consts, a quotient or a remainder is not affine.
    fn const_value(&self, value: CheckedConst, ty: IntegerType) -> Result<Sum<Root>, Refusal> {
        Ok(match value {
            CheckedConst::Value(value) => Sum::constant(Exact::from(integer_value(ty, value))),
            CheckedConst::Parameter(declaration) => Sum::term(Root::ConstGeneric(declaration)),
            CheckedConst::Derived(id) => {
                let derived = self.types.derived_const(id).map_err(|_| Refusal::Unbound)?;
                let left = self.const_value(derived.left, ty)?;
                let right = self.const_value(derived.right, ty)?;
                match derived.operation {
                    ConstOperation::Add | ConstOperation::Subtract => {
                        let sign = if derived.operation == ConstOperation::Add {
                            Exact::one()
                        } else {
                            Exact::from(-1_i128)
                        };
                        let mut sum = left;
                        sum.add_scaled(&right, &sign);
                        sum
                    }
                    ConstOperation::Multiply => match (left.as_constant(), right.as_constant()) {
                        (Some(scale), _) => right.scaled(scale),
                        (_, Some(scale)) => left.scaled(scale),
                        (None, None) => return Err(Refusal::NonAffine),
                    },
                    ConstOperation::Divide | ConstOperation::Remainder => {
                        return Err(Refusal::NonAffine);
                    }
                }
            }
        })
    }

    /// The operation a named call applies, at the types [OP-2] selects: the
    /// first operand's for an integer or float row (a nullary float row's
    /// written type argument), the written pair for a conversion.
    fn named_row(
        &self,
        spelling: &str,
        type_args: &[CheckedType],
        operands: &[CheckedType],
    ) -> Result<GoalOperation, Refusal> {
        let first = operands.first().copied();
        if let Some(operation) = named_integer_operation(spelling) {
            return Ok(GoalOperation::Integer {
                operation,
                operand_type: first.ok_or(Refusal::NoSiteAdmits)?,
            });
        }
        if let Some(operation) = named_float_operation(spelling) {
            return Ok(GoalOperation::Float {
                operation,
                operand_type: first
                    .or_else(|| type_args.first().copied())
                    .ok_or(Refusal::NoSiteAdmits)?,
            });
        }
        let pair = || match type_args {
            [source, destination] => Some((
                CheckedNumericType::from_type(*source)?,
                CheckedNumericType::from_type(*destination)?,
            )),
            _ => None,
        };
        if let Some(mode) = conversion_mode(spelling) {
            let (source, destination) = pair().ok_or(Refusal::NoSiteAdmits)?;
            return Ok(GoalOperation::NumericConversion {
                mode,
                source,
                destination,
            });
        }
        if spelling == "reinterpret" {
            let (source, destination) = pair().ok_or(Refusal::NoSiteAdmits)?;
            return Ok(GoalOperation::Reinterpret {
                source,
                destination,
            });
        }
        // A row with no clause meaning, such as an allocation.
        Err(Refusal::NoSiteAdmits)
    }
}

impl Env for Environment<'_, '_> {
    fn tree(&self) -> &SyntaxView<'_> {
        self.tree_view()
    }

    fn domain_side(&self) -> DomainSide {
        DomainSide::ProvedBefore
    }

    fn version(&self, root: &Root, entry: bool) -> Option<Version> {
        match (self.site.site, root) {
            (_, Root::Bound(_) | Root::ConstGeneric(_) | Root::Const(_)) => {
                (!entry).then_some(Version::AtPoint)
            }
            (Site::Requires, _) => (!entry).then_some(Version::Entry),
            (Site::Ensures, Root::Result(_)) => (!entry).then_some(Version::Exit),
            (Site::Ensures, Root::Parameter(ordinal)) => {
                if entry {
                    return Some(Version::Entry);
                }
                let function = self.site.function?;
                let parameter = function.parameters.get(usize::try_from(*ordinal).ok()?)?;
                Some(if super::ensures::parameter_has_exit_state(function, parameter) {
                    Version::Exit
                } else {
                    Version::Entry
                })
            }
            (Site::Ensures, _) => (!entry).then_some(Version::Exit),
            (Site::TypeInvariant | Site::HeaderInvariant | Site::LocalInvariant, _) => {
                (!entry).then_some(Version::AtPoint)
            }
        }
    }

    fn binder_declaration(&self, binder: NodeId) -> Option<DeclarationId> {
        self.types
            .declarations
            .declaration_at(binder, DeclarationRole::RangeBinder)
            .ok()
            .map(|declaration| declaration.id())
    }

    fn used_declaration(&self, pbase: NodeId) -> Option<DeclarationId> {
        self.used(pbase, &VALUE_ROLES).map(|(declaration, _)| declaration)
    }

    fn name(&self, place: NodeId, pbase: NodeId) -> Result<Name, Refusal> {
        if let Ok(Some(spelling)) = self
            .types
            .declarations
            .postcondition_selector_spelling(self.site.check_context, place)
        {
            // Only a postcondition binds the results.
            if self.site.site != Site::Ensures {
                return Err(Refusal::Unbound);
            }
            let (ordinal, ty) = Checker::active_result_datum(self.site.check_context, &spelling)
                .ok_or(Refusal::Unbound)?;
            return Ok(Name::Value {
                root: Root::Result(ordinal),
                selected: Selected::Value(ty),
            });
        }
        let (declaration, class) = self
            .used(pbase, &VALUE_ROLES)
            .ok_or(Refusal::Unbound)?;
        if let Some(expression) = self.definition(declaration) {
            return Ok(Name::Define(expression));
        }
        if let Some((binder, selected)) = self.site.binder
            && binder == declaration
        {
            return Ok(Name::Value {
                root: Root::Parameter(0),
                selected,
            });
        }
        match class {
            DeclarationClass::ConstGeneric => {
                let ty = self
                    .types
                    .const_generic_type(declaration)
                    .map_err(|_| Refusal::Unbound)?;
                // A const generic this instance does not bind stands for
                // itself, as at its function's symbolic instance.
                let argument = self
                    .site
                    .function
                    .and_then(|function| function.substitution.const_argument(declaration))
                    .unwrap_or(CheckedConst::Parameter(declaration));
                Ok(Name::Integer {
                    value: self.const_value(argument, ty)?,
                    ty,
                })
            }
            DeclarationClass::NamedConst => {
                let constant = self
                    .types
                    .constants
                    .get(&declaration)
                    .copied()
                    .ok_or(Refusal::Unbound)?;
                let constant = self
                    .types
                    .constant(constant)
                    .map_err(|_| Refusal::Unbound)?;
                match &constant.value {
                    CheckedValue::Integer { ty, bits } => Ok(Name::Integer {
                        value: Sum::constant(Exact::from(integer_value(*ty, *bits))),
                        ty: *ty,
                    }),
                    value => Ok(Name::Value {
                        root: Root::Const(declaration),
                        selected: Selected::Value(value.ty()),
                    }),
                }
            }
            DeclarationClass::Value => {
                let local = self
                    .site
                    .bindings
                    .and_then(|bindings| bindings.get(&declaration))
                    .ok_or(Refusal::Unbound)?;
                let root = self
                    .parameter_root(declaration)
                    .unwrap_or(Root::Local(local.binding));
                let selected = match local.mode {
                    CheckedMode::Own => Selected::Value(local.ty),
                    mode => Selected::Holder {
                        ty: local.ty,
                        range: mode.is_range(),
                    },
                };
                Ok(Name::Value { root, selected })
            }
            _ => Err(Refusal::NonAffine),
        }
    }

    fn literal(&self, atom: NodeId, token: usize) -> Result<Literal, Refusal> {
        let bytes = self
            .tree_view()
            .token_bytes(token)
            .map_err(|_| Refusal::NonAffine)?;
        if is_generic_numeric_literal(bytes) {
            // `0_T` or `1_T`: the numeric identity of a type parameter.
            let (declaration, _) = self
                .used(atom, &[LexicalUseRole::GenericNumericSuffix])
                .ok_or(Refusal::Unbound)?;
            let one = bytes.first() == Some(&b'1');
            let (single, double) = if one { (1.0_f32, 1.0_f64) } else { (0.0_f32, 0.0_f64) };
            return match self
                .site
                .function
                .and_then(|function| function.substitution.type_argument(declaration))
                .unwrap_or(CheckedType::Generic(declaration))
            {
                CheckedType::Float(FloatType::F32) => {
                    Ok(Literal::Float(FloatType::F32, u64::from(single.to_bits())))
                }
                CheckedType::Float(FloatType::F64) => {
                    Ok(Literal::Float(FloatType::F64, double.to_bits()))
                }
                ty @ (CheckedType::Integer(_)
                | CheckedType::Generic(_)
                | CheckedType::GenericInt(_)) => Ok(Literal::Integer(i128::from(one), ty)),
                _ => Err(Refusal::NonAffine),
            };
        }
        match self.types.declarations.parse_literal(atom, token) {
            Ok(CheckedValue::Integer { ty, bits }) => Ok(Literal::Integer(
                integer_value(ty, bits),
                CheckedType::Integer(ty),
            )),
            Ok(CheckedValue::Float { ty, bits }) => Ok(Literal::Float(ty, bits)),
            _ => Err(Refusal::NonAffine),
        }
    }

    fn step(
        &self,
        selected: Selected,
        suffix: NodeId,
        next: Option<NodeId>,
    ) -> Result<StepForm, Refusal> {
        let tree = self.tree_view();
        match tree.place_suffix(suffix).map_err(|_| Refusal::NoSiteAdmits)? {
            PlaceSuffix::Dereference => match selected {
                Selected::Holder { ty, range: true } => Ok(StepForm::Referent(Selected::Run(ty))),
                Selected::Holder { ty, range: false } => {
                    Ok(StepForm::Referent(Selected::Value(ty)))
                }
                _ => Err(Refusal::NoSiteAdmits),
            },
            PlaceSuffix::Index { .. } => match selected {
                Selected::Run(element) => Ok(StepForm::Element(Selected::Value(element))),
                Selected::Pages(element) => Ok(StepForm::Element(Selected::Run(element))),
                Selected::Value(ty) => self.element(ty).map(StepForm::Element),
                Selected::Holder { .. } => Err(Refusal::NoSiteAdmits),
            },
            PlaceSuffix::Range { .. } => Err(Refusal::NoSiteAdmits),
            PlaceSuffix::Member(member) => {
                let name = self.member_name(member.field).ok_or(Refusal::NoSiteAdmits)?;
                if let Some(variant) = member.variant {
                    let variant = self.member_name(variant).ok_or(Refusal::NoSiteAdmits)?;
                    let Selected::Value(ty) = selected else {
                        return Err(Refusal::NoSiteAdmits);
                    };
                    return self.payload(ty, &variant, &name);
                }
                let following = next
                    .and_then(|next| match tree.place_suffix(next).ok()? {
                        PlaceSuffix::Member(member) if member.variant.is_none() => {
                            self.member_name(member.field)
                        }
                        _ => None,
                    });
                match selected {
                    Selected::Value(
                        CheckedType::Window {
                            shape: WindowShape::Paged,
                            ..
                        },
                    ) if name == "pages" && following.as_deref() == Some("len") => {
                        Ok(StepForm::Measure {
                            measure: CheckedMeasure::Pages,
                            consumed: 2,
                        })
                    }
                    Selected::Value(
                        ty @ CheckedType::Window {
                            shape: WindowShape::Paged,
                            ..
                        },
                    ) if name == "pages" => match self.element(ty)? {
                        Selected::Value(element) | Selected::Run(element) => {
                            Ok(StepForm::Pages(element))
                        }
                        _ => Err(Refusal::NoSiteAdmits),
                    },
                    Selected::Run(_) if name == "len" => Ok(StepForm::Measure {
                        measure: CheckedMeasure::Length,
                        consumed: 1,
                    }),
                    Selected::Value(ty) => {
                        if let Some(measure) = super::types::measure_named(&name) {
                            let present = |ty: CheckedType| {
                                ty.measured()
                                    .is_some_and(|kind| measure.cell(kind) != MeasureCell::Absent)
                            };
                            if present(ty) {
                                return Ok(StepForm::Measure {
                                    measure,
                                    consumed: 1,
                                });
                            }
                            // [OP-14] a measure written on a boxed window
                            // reads the window inside.
                            if let Some(content) = self.box_content(ty)
                                && present(content)
                            {
                                return Ok(StepForm::Content(content));
                            }
                        }
                        self.field(ty, &name)
                    }
                    _ => Err(Refusal::NoSiteAdmits),
                }
            }
        }
    }

    fn parts(&self, ty: CheckedType) -> Parts {
        match ty {
            CheckedType::Integer(_) | CheckedType::GenericInt(_) => Parts::Integer,
            CheckedType::Generic(_) if self.symbolic() => Parts::Integer,
            CheckedType::Unit => Parts::Struct(Vec::new()),
            // [PRE-1] Bool is True first, False second.
            CheckedType::Bool => Parts::Enum(vec![(0, Vec::new()), (1, Vec::new())]),
            CheckedType::Array { element, length } => {
                match (self.types.element_type(element), length) {
                    (Ok(element), CheckedConst::Value(length)) => Parts::Array(length, element),
                    _ => Parts::Opaque,
                }
            }
            CheckedType::Nominal(nominal) => match self.types.nominal(nominal).map(|n| &n.kind) {
                Ok(CheckedNominalKind::Struct { fields }) => Parts::Struct(
                    fields
                        .iter()
                        .enumerate()
                        .map(|(ordinal, field)| (u32::try_from(ordinal).unwrap_or(u32::MAX), field.ty))
                        .collect(),
                ),
                Ok(CheckedNominalKind::Enum { variants }) => Parts::Enum(
                    variants
                        .iter()
                        .map(|variant| {
                            (
                                variant.tag,
                                variant
                                    .fields
                                    .iter()
                                    .enumerate()
                                    .map(|(ordinal, field)| {
                                        (u32::try_from(ordinal).unwrap_or(u32::MAX), field.ty)
                                    })
                                    .collect(),
                            )
                        })
                        .collect(),
                ),
                Ok(CheckedNominalKind::Box { referent, .. }) => {
                    Parts::Struct(vec![(0, *referent)])
                }
                _ => Parts::Opaque,
            },
            _ => Parts::Opaque,
        }
    }

    fn variant(&self, ty: CheckedType, variant: NodeId) -> Result<u32, Refusal> {
        let name = self
            .types
            .declarations
            .deferred_use_at(variant, crate::DeferredUseRole::TestedVariant)
            .map_err(|_| Refusal::Unbound)?
            .spelling()
            .to_owned();
        match ty {
            CheckedType::Bool => match name.as_str() {
                "True" => Ok(0),
                "False" => Ok(1),
                _ => Err(Refusal::Unbound),
            },
            CheckedType::Nominal(nominal) => match &self
                .types
                .nominal(nominal)
                .map_err(|_| Refusal::NoSiteAdmits)?
                .kind
            {
                CheckedNominalKind::Enum { variants } => variants
                    .iter()
                    .find(|candidate| candidate.name == name)
                    .map(|candidate| candidate.tag)
                    .ok_or(Refusal::Unbound),
                _ => Err(Refusal::NoSiteAdmits),
            },
            _ => Err(Refusal::NoSiteAdmits),
        }
    }

    fn call(&self, call: NodeId, operands: &[CheckedType]) -> Result<CallForm, Refusal> {
        let tree = self.tree_view();
        let callee = tree
            .first_child_with(call, Production::Callee)
            .ok()
            .flatten()
            .ok_or(Refusal::NoSiteAdmits)?;
        let usage = self
            .types
            .declarations
            .use_at_roles(
                self.site.check_context,
                callee,
                &[LexicalUseRole::IdentifierCallee, LexicalUseRole::OperationCallee],
            )
            .map_err(|_| Refusal::NoSiteAdmits)?;
        let ResolvedTarget::Operation(operation) = usage.target() else {
            // A function call's result is no relation term.
            return Err(Refusal::NonAffine);
        };
        let spelling = crate::operation_family_spelling(operation).ok_or(Refusal::NoSiteAdmits)?;
        let boolean = [
            CheckedBooleanOperation::And,
            CheckedBooleanOperation::Or,
            CheckedBooleanOperation::ExclusiveOr,
            CheckedBooleanOperation::Not,
        ]
        .into_iter()
        .find(|operation| operation.spelling() == spelling);
        if let Some(operation) = boolean {
            return Ok(CallForm::Connective(match operation {
                CheckedBooleanOperation::And => Connective::And,
                CheckedBooleanOperation::Or => Connective::Or,
                CheckedBooleanOperation::ExclusiveOr => Connective::Xor,
                CheckedBooleanOperation::Not => Connective::Not,
            }));
        }
        let type_args = match tree.argument_list(call).ok().flatten() {
            Some(targs) => tree
                .children_with(targs, Production::Targ)
                .map_err(|_| Refusal::NoSiteAdmits)?
                .into_iter()
                .map(|targ| self.type_argument(targ).ok_or(Refusal::NoSiteAdmits))
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        self.row_form(&self.named_row(spelling, &type_args, operands)?)
    }

    fn infix(&self, operator: NodeId, operands: &[CheckedType]) -> Result<CallForm, Refusal> {
        let operation = self
            .types
            .declarations
            .infix_operation(operator)
            .map_err(|_| Refusal::NoSiteAdmits)?;
        let operand_type = operands.first().copied().ok_or(Refusal::NoSiteAdmits)?;
        self.row_form(&GoalOperation::Integer {
            operation,
            operand_type,
        })
    }
}
