//! What an atomic statement does with the parts of its state, which the
//! lowering locks apart under the draft's rules [SHARE-3]: the places it may
//! write, the keys that name one entry throughout it, and whether its
//! checking uses a fact about a part its code need not reach.
use super::super::super::super::model::{
    BindingId, CheckedLoopId, CheckedMode, CheckedNominalKind, CheckedShared,
    CheckedStateParts, CheckedStateWrite, CheckedStatement, CheckedTarget, CheckedType, IntegerType,
    first_rebinding,
};
use super::super::super::super::places::{PlaceRoot, PlaceStep, Places};
use super::super::super::super::range_facts::CheckedRangeLoop;
use super::super::super::references::{HandleWatch, ReferenceValidity};
use super::super::super::{CheckStop, Checker, EffectSet, LocalBinding};
use crate::DeclarationId;
use crate::syntax::NodeId;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

/// A byte-range reference declared before a statement, watched through it.
pub(super) struct WatchedKey {
    declaration: DeclarationId,
    binding: BindingId,
    watch: Rc<HandleWatch>,
}

/// Watches what each valid byte-range reference of `bindings`, those declared
/// before an atomic statement, names while its guard and block are checked. A
/// reference that an enclosing loop may rebind is left out: the loop's later
/// iterations may give it a path not yet known here.
pub(super) fn watch_keys(bindings: &mut HashMap<DeclarationId, LocalBinding>) -> Vec<WatchedKey> {
    let mut keys = Vec::new();
    for (declaration, local) in bindings.iter_mut() {
        let Some(reference) = &local.reference else {
            continue;
        };
        if local.mode != CheckedMode::Range
            || local.ty != CheckedType::Integer(IntegerType::U8)
            || local.handle_watch.is_some()
            || reference.validity != ReferenceValidity::Valid
            || reference.paths.is_empty()
            || !reference.loop_dependencies().is_empty()
        {
            continue;
        }
        let watch = Rc::new(HandleWatch::new(reference.paths.or(&reference.anchors)));
        local.handle_watch = Some(watch.clone());
        keys.push(WatchedKey {
            declaration: *declaration,
            binding: local.binding,
            watch,
        });
    }
    keys
}

/// The bindings of the watched `keys` that name the same bytes on every path
/// through `statements`, and the end of their watches.
pub(super) fn unchanged_keys(
    keys: Vec<WatchedKey>,
    statements: &[CheckedStatement],
    bindings: &mut HashMap<DeclarationId, LocalBinding>,
) -> Vec<BindingId> {
    let mut unchanged = Vec::new();
    for key in keys {
        if let Some(local) = bindings.get_mut(&key.declaration) {
            local.handle_watch = None;
        }
        if !key.watch.disturbed() && first_rebinding(statements, key.binding).is_none() {
            unchanged.push(key.binding);
        }
    }
    unchanged.sort_by_key(|binding| binding.0);
    unchanged
}

impl Checker<'_, '_> {
    /// The parts facts of `target`, whose binding `declaration` declares:
    /// `writes` are the places the guard and block may write, and `effects`
    /// their effects, which name the same writes less exactly.
    pub(super) fn state_parts<'e>(
        &self,
        target: &CheckedTarget,
        declaration: DeclarationId,
        statements: &[CheckedStatement],
        writes: &[(NodeId, Places)],
        effects: impl Iterator<Item = &'e EffectSet>,
        keys: Vec<BindingId>,
    ) -> Result<CheckedStateParts, CheckStop> {
        let mut found: Vec<CheckedStateWrite> = Vec::new();
        let mut add = |write: CheckedStateWrite| {
            if !found.contains(&write) {
                found.push(write);
            }
        };
        for (_, places) in writes {
            for write in written_below(places, target.binding) {
                add(write);
            }
        }
        let recorded = found.clone();
        let effects = effects
            .flat_map(|effects| &effects.writes)
            .filter(|(root, _)| *root == declaration)
            .copied()
            .collect();
        for (fields, whole) in self.types.effect_graph.leading_fields(&effects) {
            if !recorded.iter().any(|write| write.fields == fields) {
                found.push(CheckedStateWrite {
                    whole,
                    fields,
                    inside_payload: false,
                });
            }
        }
        let ranged = match target.state {
            CheckedType::Nominal(nominal) => self
                .types
                .range_type_invariants
                .get(&nominal)
                .is_some_and(|clauses| !clauses.is_empty()),
            _ => false,
        };
        let mut maps = Vec::new();
        self.state_maps(target.state, &mut String::new(), &mut maps)?;
        Ok(CheckedStateParts {
            maps,
            writes: found,
            keys,
            invariants: !target.invariants.is_empty()
                || ranged
                || states_invariants(statements, &self.body.range_facts.loops),
        })
    }

    /// Adds the spelling of the field path of each map `ty` holds through
    /// struct fields alone, below `path`, in declaration order.
    fn state_maps(&self, ty: CheckedType, path: &mut String, maps: &mut Vec<String>) -> Result<(), CheckStop> {
        let CheckedType::Nominal(nominal) = ty else {
            return Ok(());
        };
        match &self.types.nominal(nominal)?.kind {
            CheckedNominalKind::Shared {
                shape: CheckedShared::Map { .. },
                ..
            } => maps.push(path.clone()),
            CheckedNominalKind::Struct { fields } => {
                for field in fields {
                    let length = path.len();
                    path.push('.');
                    path.push_str(&field.name);
                    self.state_maps(field.ty, path, maps)?;
                    path.truncate(length);
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// The writes of `places` below the root `target`, each once.
fn written_below(places: &Places, target: BindingId) -> Vec<CheckedStateWrite> {
    /// A write as read so far, and whether a descendant's cover, which does
    /// not say where a payload lies, came before any payload.
    type Read = (CheckedStateWrite, bool);
    let once = |writes: Vec<Read>| {
        let mut kept: Vec<Read> = Vec::new();
        for write in writes {
            if !kept.contains(&write) {
                kept.push(write);
            }
        }
        kept
    };
    places
        .rebuilt(
            &mut |root| {
                let write = CheckedStateWrite {
                    fields: Vec::new(),
                    whole: true,
                    inside_payload: false,
                };
                (root == PlaceRoot::Binding(target)).then_some((write, false)).into_iter().collect()
            },
            &mut |above: Vec<Read>, step| {
                once(
                    above
                        .into_iter()
                        .map(|(mut write, mut covered)| {
                            match step {
                                PlaceStep::Field(field) if write.whole => write.fields.push(field),
                                _ => write.whole = false,
                            }
                            write.inside_payload |= !covered && matches!(step, PlaceStep::Payload { .. });
                            covered |= matches!(step, PlaceStep::Descendant(_));
                            (write, covered)
                        })
                        .collect(),
                )
            },
            &mut |arms| once(arms.into_iter().flatten().collect()),
        )
        .unwrap_or_default()
        .into_iter()
        .map(|(write, _)| write)
        .collect()
}

/// Whether a statement among `statements`, nested blocks included, states an
/// invariant: one alone [INV-1], or one of a loop, affine or over a range,
/// which `loops` keeps by the loop's identity [RANGE-2].
fn states_invariants(
    statements: &[CheckedStatement],
    loops: &BTreeMap<CheckedLoopId, CheckedRangeLoop>,
) -> bool {
    statements.iter().any(|statement| match statement {
        CheckedStatement::Proof(_) => true,
        CheckedStatement::Loop {
            id,
            invariants,
            body,
            ..
        }
        | CheckedStatement::CountedRange {
            id,
            invariants,
            body,
            ..
        } => {
            !invariants.is_empty()
                || loops.get(id).is_some_and(|range| !range.invariants.is_empty() || !range.moved.is_empty())
                || states_invariants(body, loops)
        }
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            arms.iter().any(|arm| states_invariants(&arm.body, loops))
        }
        _ => false,
    })
}
