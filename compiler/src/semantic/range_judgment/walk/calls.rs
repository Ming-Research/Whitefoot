//! Call effects, entry-version frames and selected exit obligations [RANGE-2, RANGE-3].
use super::super::super::goal::CheckedRequirement;
use super::*;

/// A framed clause has already captured its arguments' values, read
/// provenance and storage versions. Only publication awaits delivery.
pub(super) struct Clause {
    id: FactId,
    route: Option<(Location, u32)>,
}

impl Clause {
    pub(super) fn publish(self, state: &mut State) {
        match self.route {
            None => state.facts.push(self.id),
            Some((at, tag)) => state.routed.push((at, tag, self.id, Vec::new())),
        }
    }
}

pub(super) enum Publication<'a> {
    Continuation,
    Join(&'a mut Vec<Clause>),
    Discard,
}

impl Walker<'_> {
    /// [RANGE-2] Snapshot only entry-rooted places, before any effect. The
    /// stored views include descriptor generations and resolved alias paths.
    pub(super) fn snapshot_entry_places(
        &mut self,
        state: &mut State,
        clause: &CheckedRangeClause,
        roots: &dyn Fn(CheckedRangeRoot) -> Option<Value>,
    ) -> BTreeMap<CheckedRangePlace, PlaceView> {
        let mut segments = BTreeSet::new();
        for binder in &clause.binders {
            segment_places(&binder.start, &mut segments);
            segment_places(&binder.end, &mut segments);
        }
        for relation in clause.relations() {
            segment_places(&relation.left, &mut segments);
            segment_places(&relation.right, &mut segments);
        }
        clause
            .places()
            .into_iter()
            .filter(|place| matches!(place.root, CheckedRangeRoot::Entry(_)))
            .map(|place| {
                let view = self.place_view(state, &place, segments.contains(&place), roots);
                (place, view)
            })
            .collect()
    }

    pub(super) fn call(
        &mut self,
        state: &mut State,
        expression: &CheckedExpression,
        publication: Publication<'_>,
    ) -> Value {
        let CheckedExpression::UserCall {
            function,
            call,
            arguments,
            result,
            formal_effects,
            formal_contract,
            routed_requirements,
            ..
        } = expression
        else {
            unreachable!("only user calls have a call boundary");
        };
        let (function, result) = (*function, *result);
        let formal = formal_effects.as_deref();
        let contract = formal_contract.as_deref();
        let mut values = Vec::with_capacity(arguments.len());
        let mut argument_reads = Vec::with_capacity(arguments.len());
        for argument in arguments.iter() {
            values.push(self.stored_value(state, argument));
            argument_reads.push(self.last_reads.clone());
        }
        let Some(callee) = self.functions.get(function.0 as usize) else {
            self.forget_all(state, call);
            return self.opaque_of(result);
        };
        let parameters: Vec<BindingId> = callee
            .parameters
            .iter()
            .map(|parameter| parameter.binding)
            .collect();
        let argument_of = |root: CheckedRangeRoot| -> Option<Value> {
            match root {
                CheckedRangeRoot::Binding(binding) => parameters
                    .iter()
                    .position(|parameter| *parameter == binding)
                    .and_then(|position| values.get(position).cloned()),
                _ => None,
            }
        };
        let requirements = contract.map_or(callee.requirements.as_slice(), |contract| {
            contract.requirements.as_slice()
        });
        for requirement in requirements {
            let subject = ObligationSubject::CallRequirement {
                callee: function,
                requires_clause: requirement.clause.clone(),
                subject: requirement.subject,
                route: None,
            };
            if self.has_ordinary(call, &subject) {
                let goal = self.goal_comparisons_with(
                    state,
                    &requirement.template.root,
                    callee,
                    &values,
                    &argument_reads,
                );
                self.ordinary_goal_with_reads(
                    state,
                    call,
                    &subject,
                    goal.as_ref()
                        .map(|goal| goal.literals.as_slice())
                        .map_err(|failure| *failure),
                    Some(&[]),
                    ordinary::GoalReads::PerComparison(
                        goal.as_ref().map_or(&[], |goal| goal.reads.as_slice()),
                    ),
                );
            }
        }
        // [RANGE-3] the callee's range requirements, at the call.
        if self.dry == 0 {
            for clause in &callee.range_facts.requirements {
                let mut scratch = state.clone();
                let frame = self.frame(&mut scratch, clause, &argument_of, &|root| match root {
                    CheckedRangeRoot::Binding(binding) => parameters
                        .iter()
                        .position(|parameter| *parameter == binding)
                        .and_then(|position| argument_reads.get(position).cloned())
                        .unwrap_or_default(),
                    _ => Vec::new(),
                });
                self.require(state, clause, &frame, call, "a call");
            }
        }
        // [RANGE-2] the four calls whose effect on a window the walk names.
        let window = (formal.is_none() && self.prelude.contains(&callee.declaration))
            .then_some(callee.name.as_str())
            .filter(|name| matches!(*name, "place_back" | "take_back" | "grow" | "grow_paged"));
        // [RANGE-5] what the call ensures, and the effect named for a window,
        // is a fact of one execution of a certified loop's body only where
        // that execution proves what the call requires. A requirement owed
        // under a route is no clause this judgment can be asked.
        // [PAR-1] What a call of an earlier member of an overlapped run
        // ensures is no fact of a later one.
        let established = match self.alone {
            _ if self.together.silent => false,
            Alone::No => true,
            Alone::Nothing => false,
            Alone::Proved => {
                (window.is_none()
                    && (matches!(publication, Publication::Discard)
                        || callee.range_facts.postconditions.is_empty()))
                    || self.requirements_hold(
                        state,
                        call,
                        callee,
                        requirements,
                        routed_requirements.is_empty(),
                        &values,
                        &argument_reads,
                    )
            }
        };
        // [RANGE-2] Entry roots refer to the argument storage before effects,
        // including prelude writes and descriptor changes. Framing now also
        // registers every named container with the ordinary forgetting walk.
        let entry_frames: Vec<_> = callee
            .range_facts
            .postconditions
            .iter()
            .map(|post| {
                self.snapshot_entry_places(state, &post.clause, &|root| match root {
                    CheckedRangeRoot::Entry(binding) => {
                        argument_of(CheckedRangeRoot::Binding(binding))
                    }
                    _ => argument_of(root),
                })
            })
            .collect();
        if window.is_some() && self.alone == Alone::Proved && !established {
            self.again.operations.insert(call.clone());
        }
        let window = window.filter(|_| established);
        let window_result = window
            .filter(|name| matches!(*name, "place_back" | "take_back"))
            .and_then(|name| self.place_window_call(state, call, name, &values, result));
        let relocated_window = window.is_some_and(|name| matches!(name, "grow" | "grow_paged"))
            && self.relocate_window_call(state, call, &values);
        // Resolve every row entry in the call-entry state: a descriptor
        // write must not change the index selected by another `.next` entry.
        let writes = formal.map_or(callee.declared_state_writes.as_slice(), |row| {
            row.writes.as_slice()
        });
        let reads = formal.map_or(callee.declared_state_reads.as_slice(), |row| {
            row.reads.as_slice()
        });
        let mut targets = Vec::new();
        for (position, parameter) in callee.parameters.iter().enumerate() {
            if !parameter.mode.is_reference()
                || ((window_result.is_some() || relocated_window) && position == 0)
            {
                continue;
            }
            let written = writes.iter().any(|path| path.root == parameter.declaration);
            let Some(Value::Ref(view)) = values.get(position).cloned() else {
                if written {
                    targets.push(effects::Write::view(View::Unknown));
                }
                continue;
            };
            // RANGE-5 retains the complete actual's conservative access.
            if written || reads.iter().any(|path| path.root == parameter.declaration) {
                self.unplaced_view(&view, written, call, state);
            }
            let rows = writes
                .iter()
                .filter(|path| path.root == parameter.declaration);
            let View::Either(members) = view else {
                for path in rows {
                    targets.push(self.call_write(state, callee, &values, position, &path.steps));
                }
                continue;
            };
            // [EFF-5, REF-1] An argument that names several places has the
            // row's writes substituted at each of them.
            let rows: Vec<_> = rows.collect();
            for member in members {
                let mut member_values = values.clone();
                member_values[position] = Value::Ref(member);
                for path in &rows {
                    targets.push(self.call_write(
                        state,
                        callee,
                        &member_values,
                        position,
                        &path.steps,
                    ));
                }
            }
        }
        for target in targets {
            self.forget_call_write(state, target);
        }
        let value = window_result.unwrap_or_else(|| match result {
            CheckedType::Integer(integer) => Value::Int(self.world.opaque(Some(integer))),
            CheckedType::Bool => self.world.boolean(Cond::Unknown),
            CheckedType::Unit | CheckedType::Float(_) => Value::Unknown,
            _ => Value::Owned(Location::root(Origin::CallResult(self.world.new_origin()))),
        });
        if !matches!(publication, Publication::Discard) {
            self.frame_postconditions(
                state,
                callee,
                &values,
                &argument_reads,
                &value,
                &entry_frames,
                established,
                publication,
            );
        }
        value
    }

    /// [RANGE-5] whether this execution proves every requirement of a call,
    /// in the state before the call's effects.
    #[allow(clippy::too_many_arguments)]
    fn requirements_hold(
        &mut self,
        state: &State,
        call: &NodePath,
        callee: &CheckedFunction,
        requirements: &[CheckedRequirement],
        unrouted: bool,
        arguments: &[Value],
        argument_reads: &[Vec<facts::ReadProvenance>],
    ) -> bool {
        let position = |root: CheckedRangeRoot| match root {
            CheckedRangeRoot::Binding(binding) => callee
                .parameters
                .iter()
                .position(|parameter| parameter.binding == binding),
            _ => None,
        };
        let held = unrouted
            && requirements.iter().all(|requirement| {
                let mut scratch = state.clone();
                let goal = self.goal_comparisons_with(
                    &mut scratch,
                    &requirement.template.root,
                    callee,
                    arguments,
                    argument_reads,
                );
                let goals = goal
                    .as_ref()
                    .map(|goal| goal.literals.as_slice())
                    .map_err(|failure| *failure);
                self.goals_hold(call, &scratch, goals, &[])
            })
            && callee.range_facts.requirements.iter().all(|clause| {
                let mut scratch = state.clone();
                let frame = self.frame(
                    &mut scratch,
                    clause,
                    &|root| position(root).and_then(|at| arguments.get(at).cloned()),
                    &|root| {
                        position(root)
                            .and_then(|at| argument_reads.get(at).cloned())
                            .unwrap_or_default()
                    },
                );
                self.framed_holds(call, state, clause, &frame)
            });
        if !held {
            self.again.calls.insert(call.clone());
        }
        held
    }

    /// [RANGE-2, CALL-6] Resolve places once, before the caller can rebind
    /// an actual. A routed clause still needs its variant after delivery.
    /// Framing registers each place with the walk even where the clauses are
    /// not `established` and none is published.
    #[allow(clippy::too_many_arguments)]
    fn frame_postconditions(
        &mut self,
        state: &mut State,
        callee: &CheckedFunction,
        arguments: &[Value],
        argument_reads: &[Vec<facts::ReadProvenance>],
        result: &Value,
        entry_frames: &[BTreeMap<CheckedRangePlace, PlaceView>],
        established: bool,
        mut publication: Publication<'_>,
    ) {
        let parameters: Vec<BindingId> = callee
            .parameters
            .iter()
            .map(|parameter| parameter.binding)
            .collect();
        for (post, entry_frame) in callee.range_facts.postconditions.iter().zip(entry_frames) {
            let mut results = self.result_values(state, Some(result), &post.results);
            let mut routed = None;
            if let Some(route) = post.route {
                let index = route.ordinal as usize;
                let Some(Some(Value::Owned(location))) = results.get(index).cloned() else {
                    continue;
                };
                let at = state.resolve(&location);
                let payload = at.child(Step::Payload {
                    variant: route.tag,
                    variants: self
                        .variant_count(post.results.get(index).copied().unwrap_or(callee.result)),
                    field: route.field,
                });
                results[index] = Some(self.read_location(state, &payload, route.payload));
                routed = Some((at, route.tag));
            }
            let roots = |root: CheckedRangeRoot| match root {
                CheckedRangeRoot::Binding(binding) => parameters
                    .iter()
                    .position(|parameter| *parameter == binding)
                    .and_then(|position| arguments.get(position).cloned()),
                CheckedRangeRoot::Result(ordinal) => results.get(ordinal as usize).cloned()?,
                CheckedRangeRoot::Entry(_) => None,
            };
            let mut frame = self.frame(state, &post.clause, &roots, &|root| match root {
                CheckedRangeRoot::Binding(binding) => parameters
                    .iter()
                    .position(|parameter| *parameter == binding)
                    .and_then(|position| argument_reads.get(position).cloned())
                    .unwrap_or_default(),
                // Imported result values are supplied by the callee. These
                // fact frames are instantiated as premises, never owed queries.
                _ => Vec::new(),
            });
            frame.places.extend(entry_frame.clone());
            if !established {
                continue;
            }
            let id = self.add_fact(post.clause.clone(), frame);
            let clause = Clause { id, route: routed };
            match &mut publication {
                Publication::Continuation => clause.publish(state),
                Publication::Join(clauses) => clauses.push(clause),
                Publication::Discard => unreachable!("discarded spawns frame no clauses"),
            }
        }
    }

    /// [CALL-4] each result ordinal a postcondition may name in `value`: the
    /// fields of a result-list value, in ordinal order, or `value` itself
    /// for a single result; `None` where there is no value.
    pub(super) fn result_values(
        &mut self,
        state: &mut State,
        value: Option<&Value>,
        results: &[CheckedType],
    ) -> Vec<Option<Value>> {
        if results.is_empty() {
            return vec![value.cloned()];
        }
        let mut out = Vec::with_capacity(results.len());
        for (ordinal, ty) in (0_u32..).zip(results) {
            out.push(value.map(|value| {
                match value {
                    Value::Owned(location) => {
                        self.read_location(state, &location.child(Step::Field(ordinal)), *ty)
                    }
                    Value::Struct(fields) => fields
                        .get(ordinal as usize)
                        .cloned()
                        .unwrap_or(Value::Unknown),
                    _ => Value::Unknown,
                }
            }));
        }
        out
    }

    /// The selected variant makes precisely its held range relations
    /// available, both at a match arm and a forwarded return [FN-9].
    pub(super) fn activate_routed_facts(&self, state: &mut State, at: &Location, tag: u32) {
        let enabled: Vec<_> = state
            .routed
            .iter()
            .filter(|(location, variant, ..)| location == at && *variant == tag)
            .map(|(_, _, fact, guards)| (*fact, guards.clone()))
            .collect();
        for (fact, guards) in enabled {
            if guards.is_empty() {
                state.facts.push(fact);
            } else {
                state.guarded.push(Guarded { fact, guards });
            }
        }
    }

    /// [ERR-3, FN-9] the propagated error returns its evaluated payload.
    /// Its fork selects only the operand's Err relations; none reaches the
    /// successful continuation.
    pub(super) fn owe_propagated_postconditions(
        &mut self,
        state: &State,
        value: Value,
        error_type: CheckedType,
        node: &NodePath,
    ) {
        let CheckedType::Nominal(nominal) = self.function.result else {
            return;
        };
        let CheckedNominalKind::Enum { variants } = &self.nominals[nominal.0 as usize].kind else {
            return;
        };
        let Some(error) = variants.iter().find(|variant| {
            variant.constructor
                == super::super::super::model::CheckedConstructor::Prelude(
                    crate::BuiltinPreludeId::ERR,
                )
        }) else {
            return;
        };
        let tag = error.tag;
        let variants = variants.len() as u32;
        let mut forked = state.clone();
        let payload = match value {
            Value::Variant {
                variant, fields, ..
            } => {
                if variant != tag {
                    return;
                }
                fields.first().cloned().unwrap_or(Value::Unknown)
            }
            Value::Owned(location) => {
                let at = forked.resolve(&location);
                if forked.variants.get(&at).is_some_and(|known| *known != tag) {
                    return;
                }
                self.activate_routed_facts(&mut forked, &at, tag);
                let payload = at.child(Step::Payload {
                    variant: tag,
                    variants,
                    field: 0,
                });
                self.read_location(&mut forked, &payload, error_type)
            }
            _ => Value::Unknown,
        };
        let returned = Value::Variant {
            variant: tag,
            variants,
            fields: vec![payload],
        };
        self.owe_postconditions(
            &mut forked,
            Some(&returned),
            &[],
            node,
            "a propagated error exit",
        );
    }

    /// [RANGE-3] the function's range postconditions an exit selects
    /// [FN-9]: `returned` is its value, including the propagated Err value.
    pub(super) fn owe_postconditions(
        &mut self,
        state: &mut State,
        returned: Option<&Value>,
        returned_reads: &[facts::ReadProvenance],
        node: &NodePath,
        site: &'static str,
    ) {
        if self.dry > 0 {
            return;
        }
        let function = self.function;
        for (index, post) in function
            .range_facts
            .postconditions
            .iter()
            .enumerate()
            .filter(|(_, post)| post.owed)
        {
            // Each route assumes only its own variant. Its activated facts
            // must not contribute to another route's exit judgment.
            let mut selected_state = state.clone();
            let state = &mut selected_state;
            if post.route.is_some() && returned.is_none() {
                continue;
            }
            let mut results = self.result_values(state, returned, &post.results);
            if let Some(route) = post.route {
                let index = route.ordinal as usize;
                let payload = match results.get(index).cloned().flatten() {
                    Some(Value::Variant {
                        variant, fields, ..
                    }) => {
                        if variant != route.tag {
                            continue;
                        }
                        fields.get(route.field as usize).cloned()
                    }
                    Some(Value::Owned(location)) => {
                        let at = state.resolve(&location);
                        if state
                            .variants
                            .get(&at)
                            .is_some_and(|known| *known != route.tag)
                        {
                            continue;
                        }
                        self.activate_routed_facts(state, &at, route.tag);
                        let payload = at.child(Step::Payload {
                            variant: route.tag,
                            variants: self.variant_count(
                                post.results.get(index).copied().unwrap_or(function.result),
                            ),
                            field: route.field,
                        });
                        Some(self.read_location(state, &payload, route.payload))
                    }
                    _ => None,
                };
                if let Some(slot) = results.get_mut(index) {
                    *slot = payload;
                }
            }
            if let Some(selected) = self.selected.get_mut(index) {
                *selected = true;
            }
            let entry = self.entry.clone();
            let roots = |root: CheckedRangeRoot| match root {
                CheckedRangeRoot::Binding(binding) => entry.get(&binding).cloned(),
                CheckedRangeRoot::Result(ordinal) => results.get(ordinal as usize).cloned()?,
                CheckedRangeRoot::Entry(_) => None,
            };
            let mut frame = self.frame(state, &post.clause, &roots, &|root| {
                // A scalar expression is exactly result zero. Aggregate and
                // routed returns need per-component origins before they can
                // supply diagnostic provenance; never merge their reads.
                if root == CheckedRangeRoot::Result(0)
                    && post.route.is_none()
                    && post.results.is_empty()
                    && matches!(returned, Some(Value::Int(_)))
                {
                    returned_reads.to_vec()
                } else {
                    Vec::new()
                }
            });
            frame.places.extend(self.entry_places.clone());
            for (root, version) in &self.entry_aggregates {
                if let Some(entry) = frame.aggregates.get_mut(root) {
                    *entry = *version;
                }
            }
            self.require(state, &post.clause, &frame, node, site);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic::tests::with_semantics;

    /// [RANGE-2] A call frame uses the argument version before ordinary
    /// effect forgetting, and retains its old descriptor generation too.
    #[test]
    fn imported_entry_places_precede_call_effects() {
        let source = br#"fn preserve(xs: &Box<Slots<u64>>) -> result: unit writes(xs) contract {
  ensures forall kept(k in 0_u64..entry(xs)^.inner.len): xs^.inner[k] unchanged;
} {
  let capacity = xs^.inner.cap;
  grow(cell: xs, capacity: capacity);
  return unit;
}

fn probe(items: &Box<Slots<u64>>) -> result: unit writes(items) {
  preserve(xs: items);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
        with_semantics(source, |outcome| {
            let crate::SemanticOutcome::Complete(program) = outcome else {
                panic!("the element-preserving relocation body must check: {outcome:?}");
            };
            let data = &program.data;
            let functions: Vec<_> = data.functions.iter().collect();
            let probe = data
                .executable_functions()
                .find(|function| function.name == "probe")
                .unwrap();
            let prelude = BTreeSet::new();
            let mut walker = Walker::new(
                &functions,
                &data.nominals,
                &data.elements,
                probe,
                Vec::new(),
                &data.constants,
                JudgmentScope::Concrete,
                &prelude,
            );
            walker.run();
            assert!(walker.issues.is_empty());
            let frame = &walker
                .facts
                .iter()
                .find(|fact| fact.clause.name == "kept")
                .unwrap()
                .frame;
            let (entry, exit) = (
                frame
                    .places
                    .iter()
                    .find(|(place, _)| matches!(place.root, CheckedRangeRoot::Entry(_)))
                    .unwrap()
                    .1,
                frame
                    .places
                    .iter()
                    .find(|(place, _)| matches!(place.root, CheckedRangeRoot::Binding(_)))
                    .unwrap()
                    .1,
            );
            let (
                PlaceView::Run {
                    version: entry_version,
                    generation: entry_generation,
                    ..
                },
                PlaceView::Run {
                    version: exit_version,
                    generation: exit_generation,
                    ..
                },
            ) = (entry, exit)
            else {
                panic!("both places denote the argument's window")
            };
            assert_ne!(
                entry_version, exit_version,
                "the row forgets the exit contents only"
            );
            assert_ne!(
                entry_generation, exit_generation,
                "the old length is a pre-call image"
            );
            assert!(matches!(
                walker.world.versions[*entry_version as usize].def,
                VersionDef::Initial
            ));
            assert!(matches!(
                walker.world.versions[*exit_version as usize].def,
                VersionDef::Fresh
            ));
        });
    }
}
