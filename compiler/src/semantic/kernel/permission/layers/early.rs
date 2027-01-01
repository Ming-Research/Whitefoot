//! The reads that overlapped executions inside a layer add to its members
//! (`crate::semantic::overlap::added`), listed from the function's analysis
//! phase: which loops and callees split is not known yet, so the list has the
//! reads of every one that may.

use super::super::super::state::words::Word;
use super::super::super::state::{Point, State, StateFailure};
use super::super::judge::Early;
use super::super::{Permissions, Verdict};
use super::{Kind, Layers};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRegionId, IrStep,
};
use crate::semantic::calls::Entries;
use crate::semantic::overlap::added::{
    CopiedEnd, CopiedWord, KeptPath, kept, run_path, run_positions,
};
use crate::semantic::overlap::{AddedRead, SharedWrite};

/// An added read, before the state it is asked of says which words it is of.
pub(super) struct Listed {
    pub(super) read: AddedRead,
    /// Where it is made.
    at: Point,
    of: Of,
}

enum Of {
    /// The run whose element the `set` at this point writes.
    Run(Point, IrPlaceId),
    /// What a copy keeps for this argument of the call at this point.
    Kept(Point, usize),
    /// The length of the run that the first steps of an entry of the written
    /// row lead to, by the entry and the number of steps.
    Length(usize, (usize, usize)),
    /// The words this path names below where the first steps of an entry of a
    /// row lead to, by the row, the entry and the number of steps.
    Copied((Entries, usize, usize), KeptPath),
    /// The pointers loaded to form the reference.
    Formation(IrPlaceId),
}

impl Listed {
    /// The reads `state` says it is, with the words of each.
    pub(super) fn early(&self, state: &mut State<'_>) -> Result<Vec<Early>, StateFailure> {
        let form = state.form();
        let call = |at: Point| match &form.blocks[at.block.index()].instructions[at.index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => Ok(call),
            _ => Err(StateFailure(format!("no call at {at:?}"))),
        };
        let words: Option<Vec<Word>> = match &self.of {
            Of::Run(at, place) => state.run_words(*place, *at)?,
            Of::Kept(at, argument) => {
                let (at, argument) = (*at, *argument);
                let call = call(at)?;
                let paths = state.kept_paths(call, argument);
                state.kept_words(call, argument, &paths)?
            }
            Of::Length(argument, run) => state.run_length_word(call(self.at)?, *argument, *run)?,
            Of::Formation(place) => state.formation_words(*place, self.at)?,
            Of::Copied(from, path) => return self.copied(state, call(self.at)?, *from, path),
        };
        Ok(vec![Early {
            read: self.read.clone(),
            at: self.at,
            words,
        }])
    }

    /// Each word a copy in the callee may keep as a read of its own: which
    /// split keeps it is known only later.
    fn copied(
        &self,
        state: &mut State<'_>,
        call: &IrAnalysisCall,
        from: (Entries, usize, usize),
        path: &KeptPath,
    ) -> Result<Vec<Early>, StateFailure> {
        let AddedRead::Copy {
            call: node,
            argument,
            exact,
            word: whole,
        } = &self.read
        else {
            return Err(StateFailure("words of a copy for another read".to_owned()));
        };
        let Some(words) = state.copied_words(call, *argument, from, path)? else {
            return Ok(vec![Early {
                read: self.read.clone(),
                at: self.at,
                words: None,
            }]);
        };
        let above = &whole.steps[..whole.steps.len() - path.steps.len()];
        Ok(words
            .into_iter()
            .map(|(word, below)| Early {
                read: AddedRead::Copy {
                    call: node.clone(),
                    argument: *argument,
                    exact: *exact,
                    word: CopiedWord {
                        steps: above.iter().copied().chain(below.steps).collect(),
                        end: below.end,
                    },
                },
                at: self.at,
                words: Some(vec![word]),
            })
            .collect())
    }
}

impl Layers<'_, '_> {
    fn instruction(&self, at: Point) -> &IrInstruction {
        &self.alone.read.form.blocks[at.block.index()].instructions[at.index]
    }

    /// What the splits and formations inside one iteration of the loop of
    /// `region` may read early.
    pub(super) fn listed_in_loop(
        &self,
        region: IrRegionId,
        permissions: &Permissions,
    ) -> Vec<Listed> {
        let tree = self.alone.tree;
        let points = tree.iteration(region);
        let mut listed = self.listed_calls(&points);
        for at in points {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) =
                self.instruction(at)
                && self.alone.read.form.analysis.places[place.index()]
                    .steps
                    .contains(&IrStep::Deref)
            {
                listed.push(Listed {
                    read: AddedRead::Formation(tree.origin(at)),
                    at,
                    of: Of::Formation(*place),
                });
            }
        }
        for item in &self.items {
            let Kind::Loop(inner, _) = item.kind else {
                continue;
            };
            if !tree.within(inner, region)
                || permissions.loops[item.number].verdict != Verdict::Granted
            {
                continue;
            }
            let (Some(at), Some(node)) = (tree.begins(inner), tree.node(inner)) else {
                continue;
            };
            let mut push = |by: Point, argument, of| {
                listed.push(Listed {
                    read: AddedRead::Loop {
                        inner: node.clone(),
                        update: SharedWrite {
                            node: tree.origin(by),
                            argument,
                        },
                    },
                    at,
                    of,
                });
            };
            for by in tree.iteration(inner) {
                match self.instruction(by) {
                    IrInstruction::Analysis(IrAnalysisInstruction::Write { place, .. }) => {
                        push(by, None, Of::Run(by, *place));
                    }
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                        for argument in written(call) {
                            push(by, Some(argument), Of::Kept(by, argument));
                        }
                    }
                    _ => {}
                }
            }
        }
        listed
    }

    /// The words that splits in the callees of the calls at `points` may read
    /// and no row names: the length of each run a written entry goes into, and
    /// what a copy keeps of every element where an entry names it of one.
    pub(super) fn listed_calls(&self, points: &[Point]) -> Vec<Listed> {
        let mut listed = Vec::new();
        for at in points.iter().copied() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) =
                self.instruction(at)
            else {
                continue;
            };
            let Some(callee) = self.alone.read.callees.get(call.callee.0 as usize) else {
                continue;
            };
            for argument in written(call) {
                for row in [Entries::Reads, Entries::Writes] {
                    let entries = call.row(callee, argument, row).unwrap_or_default();
                    for (entry, steps) in entries.iter().enumerate() {
                        for (exact, keep) in run_positions(steps).into_iter().enumerate() {
                            let path = kept(&steps[keep..]);
                            let mut whole = run_path(&steps[..keep]);
                            whole.extend_from_slice(&path.steps);
                            listed.push(Listed {
                                read: AddedRead::Copy {
                                    call: self.alone.tree.origin(at),
                                    argument,
                                    exact,
                                    word: CopiedWord {
                                        steps: whole,
                                        end: CopiedEnd::Below,
                                    },
                                },
                                at,
                                of: Of::Copied((row, entry, keep), path),
                            });
                        }
                    }
                }
                let entries = call
                    .row(callee, argument, Entries::Writes)
                    .unwrap_or_default();
                for (entry, steps) in entries.iter().enumerate() {
                    for keep in run_positions(steps) {
                        listed.push(Listed {
                            read: AddedRead::Call {
                                call: self.alone.tree.origin(at),
                                argument,
                                run: run_path(&steps[..keep]),
                            },
                            at,
                            of: Of::Length(argument, (entry, keep)),
                        });
                    }
                }
            }
        }
        listed
    }
}

/// The reference arguments of `call` that it may write through, by position.
fn written(call: &IrAnalysisCall) -> impl Iterator<Item = usize> {
    call.arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| {
            argument
                .reference
                .as_ref()
                .is_some_and(|reference| reference.written)
        })
        .map(|(position, _)| position)
}
