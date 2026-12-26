//! The active rules' judgment of an inventory: the entailment analysis with
//! its published summaries, the range judgment, the rejection each function
//! reports first, the receipts, and the permission table over the proofs kept
//! [ENT-1, RANGE-3, MOD-8, PAR-1].

use super::{Concrete, Judged};
use crate::DeclarationId;
use crate::semantic::SemanticCompilerFailure;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::check::{
    CheckStop, CheckedFunctionInventory, Checker, PermissionLedgerSource, shared_handles,
};
use crate::semantic::entailment::finalize_function_entailment;
use crate::semantic::overlap::ProgramOverlap;
use crate::semantic::overlap::storage::prepare_storage_ledger;
use crate::semantic::permission::{analyze_permission, plan_permission_separations};
use crate::semantic::permission_ledger::render_ledger;

impl Checker<'_, '_> {
    /// Judges the completed concrete inventory.
    pub(super) fn judge_concrete_active(
        &mut self,
        mut functions: Vec<CheckedFunctionInventory>,
        scope: Concrete<'_>,
    ) -> Result<Judged, CheckStop> {
        let Concrete { callees, ordinary, boundaries, executable, deferred } = scope;
        for checked in &mut functions {
            if !ordinary[checked.function.id.0 as usize] {
                continue;
            }
            checked.function.permission_separation_queries =
                plan_permission_separations(&checked.function, boundaries);
        }
        let optimistic_batch = functions.iter().any(|checked| {
            ordinary[checked.function.id.0 as usize]
                && (!checked.function.postconditions.is_empty()
                    || !checked.function.range_facts.postconditions.is_empty()
                    || Checker::statements_contain_value_if(
                        checked.function.body.as_deref().unwrap_or_default(),
                    ))
        });

        let postcondition_schedule = self.analyze_function_inventory(
            &mut functions,
            callees,
            optimistic_batch,
            Some(ordinary),
            true,
            None,
        )?;
        let (mut functions, binding_names): (Vec<_>, Vec<_>) = functions
            .into_iter()
            .map(|checked| (checked.function, checked.binding_names))
            .unzip();
        for function in &mut functions {
            function.body_disposition = function.entailment.body_disposition;
        }
        let baseline_functions = functions.iter().collect::<Vec<_>>();
        let mut ranges = crate::semantic::range_judgment::judge_program(
            &baseline_functions,
            &self.types.nominals,
            &self.types.elements,
            ordinary,
            &self.types.checked_constants,
            crate::semantic::range_judgment::JudgmentScope::Concrete,
            self.types.declarations.resolved,
        );
        #[cfg(test)]
        self.record_apart_verdicts(&functions, &ranges);
        self.types.drop_decided_range_issues(&baseline_functions, &mut ranges);
        if self.reject_entailment {
            let mut rejections = Vec::new();
            let mut rejected = vec![false; baseline_functions.len()];
            for (index, function) in baseline_functions.iter().enumerate() {
                if !ordinary[index] {
                    continue;
                }
                // A receipt stands for an accepted analysis of exactly these
                // inputs [MOD-8].
                if self.analysis.analysis_reused(index) {
                    continue;
                }
                match self
                    .types
                    .entailment_rejection_after_range(
                        function,
                        &baseline_functions,
                        &ranges[index],
                    )
                    .map_err(|stop| {
                        self.explain_summary_stop(
                            stop,
                            function,
                            &baseline_functions,
                            callees,
                            &binding_names[index],
                        )
                    })
                    .map_err(|stop| self.types.attribute_to_request(function.id, stop))
                {
                    Ok(()) => {}
                    Err(CheckStop::Issue(issue)) => {
                        rejected[index] = true;
                        let path = Checker::source_issue_path(&issue)?.clone();
                        rejections.push((
                            path,
                            self.types.concrete_instance_rank(function)?,
                            issue.rule.definition_rank(),
                            issue,
                        ));
                    }
                    Err(stop) => return Err(stop),
                }
            }
            // An accepted component's fresh analyses are kept even when
            // another component fails this check [MOD-8].
            for (index, judged) in ranges.iter().enumerate() {
                rejected[index] |= !judged.issues.is_empty();
            }
            self.record_receipts(&baseline_functions, &rejected, &postcondition_schedule);
            rejections.sort_by(|left, right| {
                left.0
                    .components()
                    .cmp(right.0.components())
                    .then(left.1.cmp(&right.1))
                    .then(left.2.cmp(&right.2))
            });
            if let Some((_, _, _, issue)) = rejections.into_iter().next() {
                return Err(CheckStop::Issue(issue));
            }
        }
        if let Some(stop) = deferred {
            return Err(stop);
        }
        if self.reject_entailment
            && let Some(issue) = ranges.iter().flat_map(|range| &range.issues).find(|issue| {
                matches!(
                    issue,
                    crate::semantic::range_judgment::RangeIssue::Unsupported { .. }
                        | crate::semantic::range_judgment::RangeIssue::Undischarged {
                            capacity: Some(_),
                            ..
                        }
                )
            })
        {
            return Err(self.range_issue(issue));
        }
        drop(baseline_functions);
        if optimistic_batch {
            for (index, function) in functions.iter_mut().enumerate() {
                // A receipt's analysis retains no derivation to prune.
                if ordinary[index] && !self.analysis.analysis_reused(index) {
                    finalize_function_entailment(&mut function.entailment);
                }
            }
        }

        // Permission is a read-only legality table over the completed checked
        // program. The affine-map rule consumes a successful OP-4 disposition
        // and exact value image retained on that program; no permission rule
        // repeats a local invariant or changes source acceptance.
        // [RANGE-3, RANGE-5] range facts are judged over the completed
        // program: every callee's range clauses are formed, and each deferred
        // ordinary record has been proved at its own site. A certificate that holds is
        // retained for the counted permission judgment below.
        for id in executable {
            if let Some(issue) = ranges[id.0 as usize].issues.first() {
                return Err(self.range_issue(issue));
            }
        }
        for (function, judged) in functions.iter_mut().zip(ranges) {
            function.range_facts.certified = judged.certified;
        }
        let certificates = crate::semantic::range_judgment::Certificates::new(
            &functions,
            &self.types.nominals,
            &self.types.elements,
            &self.types.checked_constants,
            self.types.declarations.resolved,
        );
        let (permission, permitted) = analyze_permission(
            &functions,
            boundaries,
            &shared_handles::HandleTypes::new(self.types),
            ordinary,
            &|function, questions| certificates.ask(function, questions),
        );
        #[cfg(test)]
        self.record_permission_verdicts(&functions, boundaries, &permission);
        let mut overlap = ProgramOverlap::of(&functions, boundaries, permitted);
        #[cfg(test)]
        crate::semantic::kernel::permission::recording::record_overlap(&functions, boundaries, &overlap);
        prepare_storage_ledger(
            &mut overlap,
            &PermissionLedgerSource {
                tree: &self.types.declarations.tree,
            },
        )?;
        // The ledger is rendered here because only the checker still holds the
        // syntax tree the citations name. It is pure presentation over the
        // table above and reaches no decision.
        let permission_ledger = if permission
            .functions
            .iter()
            .any(|permissions| !permissions.pairs.is_empty() || !permissions.loops.is_empty())
        {
            let ordered = crate::semantic::permission::PermissionMetadata {
                functions: executable
                    .iter()
                    .map(|id| permission.functions[id.0 as usize].clone())
                    .collect(),
            };
            render_ledger(
                &ordered,
                &PermissionLedgerSource {
                    tree: &self.types.declarations.tree,
                },
            )?
        } else {
            Vec::new()
        };

        Ok(Judged {
            functions,
            postcondition_schedule,
            #[cfg(test)]
            permission,
            overlap,
            permission_ledger,
        })
    }

    /// Checks every source-generic body once with symbolic arguments, even when
    /// no concrete instantiation is reachable from the executable program.
    /// The ordinary entailment engine is the only acceptance path: generic
    /// bodies do not receive a separate proof language or an assertion-based
    /// exception.
    pub(super) fn judge_symbolic_active(
        &mut self,
        functions: &mut [CheckedFunctionInventory],
        canonical: &[(usize, DeclarationId)],
        callees: &[EntailmentCallee],
    ) -> Result<Option<CheckStop>, CheckStop> {
        let optimistic_batch = functions.iter().any(|checked| {
            !checked.function.postconditions.is_empty()
                || !checked.function.range_facts.postconditions.is_empty()
                || Checker::statements_contain_value_if(
                    checked.function.body.as_deref().unwrap_or_default(),
                )
        });
        // Only the canonical instances are judged below, and a judged body
        // reads another function's analysis solely through the postcondition
        // summaries of its callees. Every other body of this symbolic view —
        // every nongeneric function among them — is analyzed only when its
        // component can publish a summary such a body reads; the concrete
        // phase analyzes the nongeneric ones again, so analyzing the rest
        // here would repeat that cost for a result nothing reads.
        let analyzed = Checker::generic_validation_scope(functions, canonical)?;
        let mut judged = vec![false; functions.len()];
        for (index, _) in canonical {
            judged[*index] = true;
        }
        self.analyze_function_inventory(
            functions,
            callees,
            optimistic_batch,
            Some(&analyzed),
            false,
            Some(&judged),
        )?;
        if optimistic_batch {
            for (index, (checked, analyzed)) in functions.iter_mut().zip(&analyzed).enumerate() {
                if *analyzed && !self.analysis.renamed_summaries[index] {
                    finalize_function_entailment(&mut checked.function.entailment);
                }
            }
        }
        if !self.reject_entailment {
            return Ok(None);
        }
        for checked in functions.iter_mut() {
            checked.function.body_disposition = checked.function.entailment.body_disposition;
        }
        let range_functions = functions
            .iter()
            .map(|checked| &checked.function)
            .collect::<Vec<_>>();
        let mut ranges = crate::semantic::range_judgment::judge_program(
            &range_functions,
            &self.types.nominals,
            &self.types.elements,
            &judged,
            &self.types.checked_constants,
            crate::semantic::range_judgment::JudgmentScope::Symbolic,
            self.types.declarations.resolved,
        );
        self.types.drop_decided_range_issues(&range_functions, &mut ranges);
        for (index, declaration) in canonical {
            let checked = functions
                .get(*index)
                .filter(|checked| checked.function.declaration == *declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            self.types
                .entailment_rejection_after_range(
                    &checked.function,
                    &range_functions,
                    &ranges[*index],
                )
                .map_err(|stop| {
                    self.types.explain_unavailable_summary(
                        stop,
                        &checked.function,
                        &range_functions,
                        &crate::semantic::check::summary_repairs::SummaryRepairInputs {
                            callees,
                            contract_queries: &self.analysis.contract_queries,
                            binding_names: &checked.binding_names,
                            judge_conditions: true,
                        },
                    )
                })?;
        }
        if let Some(issue) = ranges.iter().flat_map(|range| &range.issues).find(|issue| {
            matches!(
                issue,
                crate::semantic::range_judgment::RangeIssue::Unsupported { .. }
                    | crate::semantic::range_judgment::RangeIssue::Undischarged {
                        capacity: Some(_),
                        ..
                    }
            )
        }) {
            return Ok(Some(self.range_issue(issue)));
        }
        for (index, _) in canonical {
            if let Some(issue) = ranges[*index].issues.first() {
                return Err(self.range_issue(issue));
            }
        }
        Ok(None)
    }
}
