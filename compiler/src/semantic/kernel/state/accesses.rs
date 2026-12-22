//! The accesses of each instruction, defined once [GRAM-13]: the reads,
//! writes and consumptions its construct-table rows give, a call's being its
//! callee's declared row with the actual paths substituted [EFF-5]. A loop's
//! write set [STATE-5] and the overlap permission [PAR-1] read this one list.

use super::table::{NamedPlaces, Raw, RawPath, Subscripts};
use super::values::Path;
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId};
use crate::semantic::model::CheckedEffectStep;

/// What an access does to its place [GRAM-13].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AccessKind {
    Read,
    Write,
    /// A consumption, which the parallel footprint counts as a write
    /// [PAR-1].
    Consume,
}

impl AccessKind {
    /// Whether the parallel footprint counts the access as a write [PAR-1].
    pub(crate) const fn writes(self) -> bool {
        matches!(self, Self::Write | Self::Consume)
    }
}

/// The place an access names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Accessed {
    /// A path below a root.
    Path { root: IrRootId, path: Path },
    /// A place that is not resolved: within these roots, or anywhere where
    /// none are known. It overlaps every place of those roots [PAR-1].
    Unresolved { within: Option<Vec<IrRootId>> },
}

impl Accessed {
    /// Whether the place may lie in `root`.
    pub(crate) fn may_reach(&self, root: IrRootId) -> bool {
        match self {
            Self::Path { root: at, .. } => *at == root,
            Self::Unresolved { within } => within.as_ref().is_none_or(|roots| roots.contains(&root)),
        }
    }
}

/// One access of an instruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Access {
    pub(crate) kind: AccessKind,
    pub(crate) place: Accessed,
    /// The reference argument of a call whose row entry the access is.
    pub(crate) argument: Option<u32>,
}

/// The paths one reference argument's row entries name at each place the
/// argument may name, the actual paths substituted [EFF-5].
pub(super) struct ArgumentRows {
    /// How many places the argument may name.
    pub(super) places: usize,
    /// Each place converted, with its paths; `None` where one is not known.
    pub(super) rows: Vec<(IrRootId, Option<Vec<Path>>)>,
}

impl State<'_> {
    /// The accesses of the instruction at `point`, each subscript its value
    /// class; none for an instruction outside the analysis phase.
    pub(crate) fn accesses(&mut self, point: Point) -> Result<Vec<Access>, StateFailure> {
        self.accesses_with(point, Subscripts::Classes)
    }

    /// The accesses of the instruction at `point`, its subscripts as
    /// `subscripts` gives them.
    pub(super) fn accesses_with(&mut self, point: Point, subscripts: Subscripts) -> Result<Vec<Access>, StateFailure> {
        let form = self.form;
        let instruction = form
            .blocks
            .get(point.block.index())
            .and_then(|block| block.instructions.get(point.index))
            .ok_or_else(|| StateFailure(format!("no instruction at {point:?}")))?;
        let IrInstruction::Analysis(instruction) = instruction else {
            return Ok(Vec::new());
        };
        let mut accesses = Vec::new();
        match instruction {
            IrAnalysisInstruction::Read { place, .. } => {
                self.place_accesses(AccessKind::Read, *place, point, subscripts, &[], &mut accesses)?;
            }
            IrAnalysisInstruction::Take { place, .. } => {
                self.place_accesses(AccessKind::Consume, *place, point, subscripts, &[], &mut accesses)?;
            }
            IrAnalysisInstruction::Write {
                place, new_contents, ..
            } => {
                let written = new_contents.iter().map(|write| write.root).collect::<Vec<_>>();
                self.place_accesses(AccessKind::Write, *place, point, subscripts, &written, &mut accesses)?;
            }
            IrAnalysisInstruction::Rebind { root, .. } | IrAnalysisInstruction::Hold { root, .. } => {
                accesses.push(Access {
                    kind: AccessKind::Write,
                    place: Accessed::Path {
                        root: *root,
                        path: Vec::new(),
                    },
                    argument: None,
                });
            }
            IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => self.call_accesses(call, subscripts, &mut accesses)?,
            // Naming a referent reads and writes none of it [REF-1], a
            // compiler-derived release is no access of the construct table
            // [STOR-3, GRAM-13], and the other kinds compute from values the
            // function already holds.
            IrAnalysisInstruction::EntryContent { .. }
            | IrAnalysisInstruction::Release { .. }
            | IrAnalysisInstruction::Borrow { .. }
            | IrAnalysisInstruction::Literal { .. }
            | IrAnalysisInstruction::Construct { .. }
            | IrAnalysisInstruction::Destructure { .. }
            | IrAnalysisInstruction::Project { .. }
            | IrAnalysisInstruction::Await { .. }
            | IrAnalysisInstruction::Discard { .. }
            | IrAnalysisInstruction::ContextAwait { .. }
            | IrAnalysisInstruction::Proof(_) => {}
            // The expansion's placeholders, which the lowering rewrites put
            // in after the analysis phase this state is formed over.
            IrAnalysisInstruction::ContextJoin { .. }
            | IrAnalysisInstruction::Atomic(_)
            | IrAnalysisInstruction::ByteProbe { .. }
            | IrAnalysisInstruction::LoopSplit { .. }
            | IrAnalysisInstruction::GuardedCall { .. } => {
                return Err(StateFailure(format!(
                    "the instruction at {point:?} is of a phase after the analysis phase"
                )));
            }
        }
        Ok(accesses)
    }

    /// The accesses of one kind of each place `place` may name at `point`;
    /// a root of `reached` that no resolved place lies in is accessed
    /// unresolved.
    fn place_accesses(
        &mut self,
        kind: AccessKind,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
        reached: &[IrRootId],
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let Some(targets) = self.resolve_place(place, point)? else {
            let ir_place = &self.form.analysis.places[place.index()];
            let mut within = vec![ir_place.base];
            within.extend(ir_place.possible_roots.iter().copied());
            within.extend(reached.iter().copied());
            within.sort_unstable_by_key(|root| root.0);
            within.dedup();
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved { within: Some(within) },
                argument: None,
            });
            return Ok(());
        };
        self.target_accesses(kind, &targets, subscripts, None, accesses)?;
        for root in reached {
            if !targets.iter().any(|(target, _)| target == root) {
                accesses.push(Access {
                    kind,
                    place: Accessed::Unresolved {
                        within: Some(vec![*root]),
                    },
                    argument: None,
                });
            }
        }
        Ok(())
    }

    /// One access of `kind` for each resolved target, of the call argument
    /// `argument` where it is one.
    fn target_accesses(
        &mut self,
        kind: AccessKind,
        targets: &[(IrRootId, RawPath)],
        subscripts: Subscripts,
        argument: Option<u32>,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        for (root, raw) in targets {
            let start = self.root_named(*root)?;
            let place = match self.convert(start, raw, subscripts, None)? {
                Some(path) => Accessed::Path { root: *root, path },
                None => Accessed::Unresolved {
                    within: Some(vec![*root]),
                },
            };
            accesses.push(Access { kind, place, argument });
        }
        Ok(())
    }

    /// A call's accesses: each entry of its callee's declared row with the
    /// actual paths substituted [EFF-5]. A prelude storage row writes the
    /// whole place each written argument names, which covers every entry
    /// of its row. A call whose row the state does not hold accesses every
    /// root its reference arguments may name.
    fn call_accesses(
        &mut self,
        call: &IrAnalysisCall,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        let storage = self.storage_row(call)?.is_some();
        let known = call.formal_effects.is_none() && call.arguments.len() == callee.parameter_declarations.len();
        for (position, argument) in call.arguments.iter().enumerate() {
            let Some(reference) = &argument.reference else {
                continue;
            };
            let at = u32::try_from(position).ok();
            let unknown = |kind| Access {
                kind,
                place: Accessed::Unresolved {
                    within: Some(reference.roots.clone()),
                },
                argument: at,
            };
            if !known {
                accesses.push(unknown(AccessKind::Read));
                if reference.written {
                    accesses.push(unknown(AccessKind::Write));
                }
                continue;
            }
            match &callee.parameter_reads {
                Some(reads) => {
                    let entries = reads.get(position).map_or(&[][..], Vec::as_slice);
                    if !entries.is_empty() {
                        self.row_accesses(AccessKind::Read, call, position, entries, subscripts, accesses)?;
                    }
                }
                None => accesses.push(unknown(AccessKind::Read)),
            }
            if !reference.written {
                continue;
            }
            if storage {
                let Some(targets) = self.path_targets(argument.value, &mut NamedPlaces::new())? else {
                    accesses.push(unknown(AccessKind::Write));
                    continue;
                };
                self.target_accesses(AccessKind::Write, &targets, subscripts, at, accesses)?;
                continue;
            }
            let entries = callee.parameter_writes.get(position).map_or(&[][..], Vec::as_slice);
            let reached = self.row_accesses(AccessKind::Write, call, position, entries, subscripts, accesses)?;
            for root in &reference.roots {
                if !reached.contains(root) {
                    accesses.push(Access {
                        kind: AccessKind::Write,
                        place: Accessed::Unresolved {
                            within: Some(vec![*root]),
                        },
                        argument: at,
                    });
                }
            }
        }
        Ok(())
    }

    /// The accesses of one kind a reference argument's row entries give,
    /// and the roots they reach.
    fn row_accesses(
        &mut self,
        kind: AccessKind,
        call: &IrAnalysisCall,
        position: usize,
        entries: &[Vec<CheckedEffectStep>],
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<Vec<IrRootId>, StateFailure> {
        let argument = u32::try_from(position).ok();
        let Some(rows) = self.argument_rows(call, position, entries, None, subscripts, None)? else {
            let within = call
                .arguments
                .get(position)
                .and_then(|argument| argument.reference.as_ref())
                .map(|reference| reference.roots.clone());
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved { within },
                argument,
            });
            return Ok(Vec::new());
        };
        let mut reached = Vec::new();
        for (root, paths) in rows.rows {
            reached.push(root);
            match paths {
                Some(paths) => accesses.extend(paths.into_iter().map(|path| Access {
                    kind,
                    place: Accessed::Path { root, path },
                    argument,
                })),
                None => accesses.push(Access {
                    kind,
                    place: Accessed::Unresolved {
                        within: Some(vec![root]),
                    },
                    argument,
                }),
            }
        }
        Ok(reached)
    }

    /// The paths a reference argument's row entries name at each place the
    /// argument may name, the actual paths substituted [EFF-5]: below the
    /// whole argument, the whole argument itself where the row has no
    /// entry. `None` where the argument's places are not known. Only the
    /// places at `only` are converted where it is given.
    pub(super) fn argument_rows(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        entries: &[Vec<CheckedEffectStep>],
        only: Option<IrRootId>,
        subscripts: Subscripts,
        previous: Option<crate::ir::IrValueId>,
    ) -> Result<Option<ArgumentRows>, StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        let Some(argument) = call.arguments.get(position) else {
            return Ok(None);
        };
        let Some(targets) = self.path_targets(argument.value, &mut NamedPlaces::new())? else {
            return Ok(None);
        };
        let mut rows = Vec::new();
        for (target, base) in &targets {
            if only.is_some_and(|only| only != *target) {
                continue;
            }
            let mut raws = Vec::new();
            if entries.is_empty() {
                raws.push(base.clone());
            }
            let substituted = entries
                .iter()
                .map(|entry| {
                    substitute(call, &callee.parameter_declarations, entry).map(|steps| {
                        let mut full = base.clone();
                        full.extend(steps);
                        full
                    })
                })
                .collect::<Option<Vec<_>>>();
            let paths = match substituted {
                Some(substituted) => {
                    raws.extend(substituted);
                    self.converted(*target, &raws, subscripts, previous)?
                }
                None => None,
            };
            rows.push((*target, paths));
        }
        Ok(Some(ArgumentRows {
            places: targets.len(),
            rows,
        }))
    }

    /// Each raw path below `root` converted; `None` where one is not known.
    fn converted(
        &mut self,
        root: IrRootId,
        raws: &[RawPath],
        subscripts: Subscripts,
        previous: Option<crate::ir::IrValueId>,
    ) -> Result<Option<Vec<Path>>, StateFailure> {
        let start = self.root_named(root)?;
        let mut paths = Vec::with_capacity(raws.len());
        for raw in raws {
            match self.convert(start, raw, subscripts, previous)? {
                Some(path) => paths.push(path),
                None => return Ok(None),
            }
        }
        Ok(Some(paths))
    }
}

/// A row's steps with the actual values of the callee's index parameters.
fn substitute(
    call: &IrAnalysisCall,
    declarations: &[crate::DeclarationId],
    steps: &[CheckedEffectStep],
) -> Option<RawPath> {
    use crate::ir::IrStep;
    let value = |declaration: crate::DeclarationId| {
        declarations
            .iter()
            .position(|candidate| *candidate == declaration)
            .and_then(|position| call.arguments.get(position))
            .map(|argument| argument.value)
    };
    steps
        .iter()
        .map(|step| {
            Some(match *step {
                CheckedEffectStep::Field(field) => Raw::Ir(IrStep::Field(field)),
                CheckedEffectStep::Deref => Raw::Ir(IrStep::Deref),
                CheckedEffectStep::Payload { variant, field } => Raw::Ir(IrStep::Payload { variant, field }),
                CheckedEffectStep::Index(declaration) => Raw::Ir(IrStep::Index {
                    offset: value(declaration)?,
                    target_domain: None,
                }),
                CheckedEffectStep::Page(declaration) => Raw::Ir(IrStep::Page(value(declaration)?)),
                CheckedEffectStep::Range { start, end } => Raw::Ir(IrStep::Range {
                    start: value(start)?,
                    end: value(end)?,
                }),
                CheckedEffectStep::Part(part) => Raw::Part(part),
                CheckedEffectStep::Measure(measure) => Raw::Ir(IrStep::Measure(measure)),
            })
        })
        .collect()
}
