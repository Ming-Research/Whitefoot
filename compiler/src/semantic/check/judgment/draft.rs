//! The draft rules' judgment of an inventory [`crate::RuleSet::Draft`]: each
//! function by the new checker's answers alone, and what of an accepted
//! program may overlap by the new checker's permission [PAR-1, PAR-2]. No
//! entry of the active checker is called here.

use std::borrow::Cow;

use super::{Concrete, Judged};
use crate::DeclarationId;
use crate::ir::IrFunction;
use crate::semantic::analysis_form::{AnalysisInputs, build, judge_form};
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::check::analysis_inputs::Shared;
use crate::semantic::check::{CheckStop, CheckedFunctionInventory, Checker, PermissionLedgerSource, TypeContext};
use crate::semantic::entailment::PostconditionSchedule;
use crate::semantic::check::receipts::{DraftReceipts, KeptPermissions, PermissionRecords, Reach};
use crate::semantic::kernel::permission::accumulate::{AnswerRecords, Answers, Summaries};
use crate::semantic::kernel::permission::{Bodies, Boundary, Permissions, Program, Read, judge, report};
use crate::semantic::kernel::sources::Names;
use crate::semantic::kernel::state::StateFailure;
use crate::semantic::model::{CheckedBodyDisposition, CheckedFunction};
use crate::semantic::overlap::storage::{LedgerSource, prepare_storage_ledger};
use crate::semantic::overlap::{Permitted, ProgramOverlap};
use crate::semantic::permission_ledger::LedgerLine;
use crate::NodePath;
use crate::semantic::{SemanticCompilerFailure, SemanticIssue};

/// How much of a statement the permission report spells.
const SPELLED: usize = 60;

impl Checker<'_, '_> {
    /// Judges the completed concrete inventory.
    pub(super) fn judge_concrete_draft(
        &mut self,
        mut functions: Vec<CheckedFunctionInventory>,
        scope: Concrete<'_>,
    ) -> Result<Judged, CheckStop> {
        let Concrete { callees, ordinary, boundaries, executable, deferred } = scope;
        // [OP-5, FN-2] an instance's concrete arguments may decide a
        // condition its generic body needs for others.
        let judge_conditions = functions
            .iter()
            .map(|checked| !self.types.is_generic_instance(&checked.function))
            .collect();
        let judged = |index: usize| ordinary[index];
        let shared = self.types.shared_inputs(judge_conditions)?;
        // Nothing reads the overlap of a unit that is not lowered.
        let reach = if self.types.verdict_scope.lowers() {
            Some(Reach {
                boundaries: functions
                    .iter()
                    .map(|checked| Ok(Boundary { one_word: self.types.one_word_boundary(checked.function.id)? }))
                    .collect::<Result<_, CheckStop>>()?,
                handles: self.types.nominals_holding_handles(),
                rows: boundaries,
                executable,
            })
        } else {
            None
        };
        // A record says a function was accepted, so a check that reports no
        // rejection reads and writes none.
        let receipts = self
            .receipts
            .filter(|_| self.reject_entailment)
            .map(|store| self.draft_receipts(store, &functions, callees, (&shared, reach.as_ref()), judged))
            .transpose()?;
        let settled = |index: usize| receipts.as_ref().and_then(|receipts| receipts.settled(index));
        for (index, checked) in functions.iter_mut().enumerate() {
            if settled(index) == Some(true) {
                checked.function.body_disposition = CheckedBodyDisposition::Uninhabited { contradiction: None };
            }
        }
        self.judge_forms(&mut functions, callees, &shared, |index| judged(index) && settled(index).is_none())?;
        #[cfg(test)]
        {
            // The active checker has no verdict of this inventory.
            self.spell_permission_nodes();
            crate::semantic::kernel::permission::recording::record_old(Vec::new());
        }
        if self.reject_entailment {
            let mut rejections = Vec::new();
            for (index, checked) in functions.iter().enumerate() {
                if !judged(index) || settled(index).is_some() {
                    continue;
                }
                let function = &checked.function;
                match self.types.draft_verdict(function).map_err(|stop| self.types.attribute_to_request(function.id, stop)) {
                    Ok(()) => {
                        if let Some(receipts) = &receipts {
                            let uninhabited = matches!(function.body_disposition, CheckedBodyDisposition::Uninhabited { .. });
                            receipts.accepted(index, uninhabited);
                        }
                    }
                    Err(CheckStop::Issue(issue)) => {
                        let path = Checker::source_issue_path(&issue)?.clone();
                        rejections.push((path, self.types.concrete_instance_rank(function)?, issue));
                    }
                    Err(stop) => return Err(stop),
                }
            }
            rejections.sort_by(|(left, left_rank, left_issue), (right, right_rank, right_issue)| {
                left.components()
                    .cmp(right.components())
                    .then(left_rank.cmp(right_rank))
                    .then(left_issue.rule.definition_rank().cmp(&right_issue.rule.definition_rank()))
            });
            if let Some(issue) = SemanticIssue::first_of(rejections.into_iter().map(|(_, _, issue)| issue)) {
                return Err(CheckStop::Issue(issue));
            }
        }
        if let Some(stop) = deferred {
            return Err(stop);
        }
        let mut permitted = vec![Permitted::default(); functions.len()];
        #[cfg(test)]
        let mut answered = Vec::new();
        let mut permission_ledger = Vec::new();
        if let Some(reach) = &reach {
            let judged = self.types.permissions(&functions, callees, &shared, reach, receipts.as_ref())?;
            for (id, permissions) in executable.iter().zip(&judged) {
                permitted[id.0 as usize] = permissions.permitted();
            }
            permission_ledger = self.types.permission_report(&judged)?;
            #[cfg(test)]
            answered.extend(executable.iter().copied().zip(judged));
        }
        let functions = functions.into_iter().map(|checked| checked.function).collect::<Vec<_>>();
        let mut overlap = ProgramOverlap::of(&functions, boundaries, permitted);
        #[cfg(test)]
        crate::semantic::kernel::permission::recording::record_overlap(&functions, boundaries, &overlap);
        prepare_storage_ledger(&mut overlap, &PermissionLedgerSource { tree: &self.types.declarations.tree })?;
        Ok(Judged {
            functions,
            postcondition_schedule: PostconditionSchedule::default(),
            #[cfg(test)]
            permission: crate::semantic::overlap::table::PermissionTable::of(
                &functions,
                boundaries,
                answered.into_iter(),
                &overlap,
            ),
            overlap,
            permission_ledger,
        })
    }

    /// Judges the `canonical` instance of each generic declaration, and no
    /// other: a call assumes its callee's contract, whatever the callee's body.
    pub(super) fn judge_symbolic_draft(
        &mut self,
        functions: &mut [CheckedFunctionInventory],
        canonical: &[(usize, DeclarationId)],
        callees: &[EntailmentCallee],
    ) -> Result<Option<CheckStop>, CheckStop> {
        let mut judged = vec![false; functions.len()];
        for (index, _) in canonical {
            *judged.get_mut(*index).ok_or(SemanticCompilerFailure::InvalidResolution)? = true;
        }
        let shared = self.types.shared_inputs(judged.clone())?;
        self.judge_forms(functions, callees, &shared, |index| judged[index])?;
        if !self.reject_entailment {
            return Ok(None);
        }
        let mut rejections = Vec::new();
        for (index, declaration) in canonical {
            let checked = functions
                .get(*index)
                .filter(|checked| checked.function.declaration == *declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            match self.types.draft_verdict(&checked.function) {
                Ok(()) => {}
                Err(CheckStop::Issue(issue)) => rejections.push(issue),
                // A stop after a rejection is not reached.
                Err(_) if !rejections.is_empty() => break,
                Err(stop) => return Err(stop),
            }
        }
        match SemanticIssue::first_of(rejections) {
            Some(issue) => Err(CheckStop::Issue(issue)),
            None => Ok(None),
        }
    }

    /// Runs the new checker over the body and the contract of each function
    /// `judged` marks, and keeps what it gives for [`TypeContext::draft_verdict`].
    fn judge_forms(
        &mut self,
        functions: &mut [CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        shared: &Shared,
        judged: impl Fn(usize) -> bool,
    ) -> Result<(), CheckStop> {
        #[cfg(test)]
        self.types.open_permission_group(functions, callees);
        let bodies = (0..functions.len())
            .filter(|index| judged(*index) && functions[*index].function.body.is_some())
            .collect::<Vec<_>>();
        let runs = {
            let functions = &*functions;
            self.types.with_inputs(functions, callees, shared, |inputs| {
                crate::in_parallel(&bodies, |index| judge_form(&functions[*index].function, inputs))
            })
        };
        self.types.draft_runs.clear();
        for (index, run) in bodies.into_iter().zip(runs) {
            let function = &mut functions[index].function;
            #[cfg_attr(not(test), expect(unused_mut, reason = "a test leaves a clause not judged"))]
            let mut run = run?;
            #[cfg(test)]
            if let Ok(sources) = &mut run.sources {
                let source = PermissionLedgerSource { tree: &self.types.declarations.tree };
                crate::semantic::withheld::unjudge(function, sources, |clause| source.spelling(clause).unwrap_or_default());
            }
            if run.sources.as_ref().is_ok_and(|sources| sources.uninhabited) {
                function.body_disposition = CheckedBodyDisposition::Uninhabited { contradiction: None };
            }
            self.types.draft_runs.insert(function.id, run);
        }
        self.types.judge_contracts(functions, callees, &shared.contracts, &shared.supplied, judged)
    }
}

impl TypeContext<'_> {
    /// The permissions of each function `reach` lowers, all of them accepted:
    /// those an earlier check kept where the answers they stand on are the
    /// present ones, and else judged here.
    fn permissions(
        &self,
        functions: &[CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        shared: &Shared,
        reach: &Reach<'_>,
        receipts: Option<&DraftReceipts<'_>>,
    ) -> Result<Vec<Permissions>, CheckStop> {
        let records = receipts.map(|receipts| PermissionRecords::new(receipts, self, functions));
        let judged = self.with_inputs(functions, callees, shared, |inputs| {
            let program = Program {
                callees,
                types: self.state_types(),
                bodies: &Formed { functions, inputs },
                boundaries: &reach.boundaries,
                handles: &reach.handles,
                rows: reach.rows,
            };
            let answers = Answers::kept_in(records.as_ref().map(|records| records as &dyn AnswerRecords));
            crate::in_parallel(reach.executable, |id| -> Result<Permissions, SemanticCompilerFailure> {
                let index = id.0 as usize;
                let function = &functions[index].function;
                if function.body.is_none() {
                    return Ok(Permissions::default());
                }
                if let Some(kept) = records.as_ref().and_then(|records| records.permissions(index))
                    && Summaries::new(&program, &answers).stand(&kept.asked)
                {
                    return Ok(kept.permissions);
                }
                let form = build(function, inputs)?;
                let read = Read {
                    function,
                    form: &form,
                    contracts: inputs.contracts,
                    names: &Names::of(function, &form, inputs),
                    callees,
                    types: program.types,
                };
                let mut summaries = Summaries::new(&program, &answers);
                let permissions = judge::permissions(&program, read, &mut summaries)
                    .map_err(|why| SemanticCompilerFailure::state(*id, why))?;
                let Some(records) = &records else {
                    return Ok(permissions);
                };
                let kept = KeptPermissions { permissions, asked: summaries.asked() };
                records.judged(index, &kept);
                Ok(kept.permissions)
            })
        });
        judged.into_iter().map(|judged| judged.map_err(CheckStop::from)).collect()
    }

    /// The report of `permissions` in source order; a line two instances of
    /// one declaration share is given once.
    fn permission_report(&self, permissions: &[Permissions]) -> Result<Vec<LedgerLine>, CheckStop> {
        let source = PermissionLedgerSource { tree: &self.declarations.tree };
        let spell = |node: &NodePath| -> Result<String, SemanticCompilerFailure> {
            let (path, line) = source.location(node)?;
            let text = source.spelling(node)?;
            let words = text.split_whitespace().collect::<Vec<_>>().join(" ");
            let shown = words.chars().take(SPELLED).collect::<String>();
            let cut = if shown.len() < words.len() { " ..." } else { "" };
            Ok(format!("`{shown}{cut}` ({path}:{line})"))
        };
        let mut lines = Vec::new();
        for permissions in permissions {
            for line in report::lines(permissions, spell)? {
                lines.push((source.location(line.at)?, line.text));
            }
        }
        lines.sort();
        lines.dedup();
        Ok(lines.into_iter().map(|(_, text)| LedgerLine { text }).collect())
    }
}

/// The bodies of an inventory, each formed when it is asked for.
struct Formed<'f> {
    functions: &'f [CheckedFunctionInventory],
    inputs: &'f AnalysisInputs<'f>,
}

impl Bodies for Formed<'_> {
    fn body(&self, function: u32) -> Result<Option<(&CheckedFunction, Cow<'_, IrFunction>)>, StateFailure> {
        let Some(checked) = self.functions.get(function as usize).filter(|checked| checked.function.body.is_some()) else {
            return Ok(None);
        };
        let form = build(&checked.function, self.inputs)
            .map_err(|failure| StateFailure(format!("a callee's analysis phase does not form: {failure:?}")))?;
        Ok(Some((&checked.function, Cow::Owned(form))))
    }
}
