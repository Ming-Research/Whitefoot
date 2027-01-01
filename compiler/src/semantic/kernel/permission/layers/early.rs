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
use crate::semantic::overlap::added::{run_path, run_positions};
use crate::semantic::overlap::{AddedRead, SharedWrite};

/// An added read, before the state it is asked of says which words it is of.
pub(super) struct Listed {
    pub(super) read: AddedRead,
    /// Where it is made.
    at: Point,
    of: Of,
}

#[derive(Clone, Copy)]
enum Of {
    /// The run whose element the `set` at this point writes.
    Run(Point, IrPlaceId),
    /// What a copy keeps for this argument of the call at this point.
    Kept(Point, usize),
    /// The length of the run that the first steps of an entry of the written
    /// row lead to, by the entry and the number of steps.
    Length(usize, (usize, usize)),
    /// The pointers loaded to form the reference.
    Formation(IrPlaceId),
}

impl Listed {
    /// The read with the words `state` says it is of.
    pub(super) fn early(&self, state: &mut State<'_>) -> Result<Early, StateFailure> {
        let form = state.form();
        let call = |at: Point| match &form.blocks[at.block.index()].instructions[at.index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => Ok(call),
            _ => Err(StateFailure(format!("no call at {at:?}"))),
        };
        let words: Option<Vec<Word>> = match self.of {
            Of::Run(at, place) => state.run_words(place, at)?,
            Of::Kept(at, argument) => {
                let call = call(at)?;
                let paths = state.kept_paths(call, argument);
                state.kept_words(call, argument, &paths)?
            }
            Of::Length(argument, run) => state.run_length_word(call(self.at)?, argument, run)?,
            Of::Formation(place) => state.formation_words(place, self.at)?,
        };
        Ok(Early {
            read: self.read.clone(),
            at: self.at,
            words,
        })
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

    /// The lengths that splits in the callees of the calls at `points` may
    /// take, which no row names: of each run a written entry goes into.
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
