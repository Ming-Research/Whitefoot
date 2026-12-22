//! The accesses of each instruction, defined once [GRAM-13]: the reads,
//! writes and consumptions its construct-table rows give, a call's being its
//! callee's declared row with the actual paths substituted [EFF-5]. Reaching
//! a place also reads what selects it: the reference variable it is reached
//! through [REF-1], the length a page takes its extent from [REF-4] and what
//! a shared map's key names [OP-4]. A loop's write set [STATE-5] and the
//! overlap permission [PAR-1] read this one list.

use super::table::Subscripts;
use super::targets::{Offset, Raw, RawPath, Target};
use super::values::Path;
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrStep, IrValueId};
use crate::semantic::model::{CheckedEffectStep, CheckedMeasure, CheckedType, IntegerType};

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
/// argument may name, the actual paths substituted [EFF-5]; `None` at a place
/// where one is not known.
type ArgumentRows = Vec<(IrRootId, Option<Vec<Path>>)>;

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
                // An atomic statement on an entry of a shared map finds the
                // entry by what its key names [SHARE-2].
                if let IrAnalysisInstruction::Hold { key: Some(key), .. } = instruction {
                    self.key_accesses(*key, subscripts, &mut accesses)?;
                }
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
            // Naming a referent reads and writes none of it [REF-1], only
            // what selects it.
            IrAnalysisInstruction::Borrow { place, .. } => {
                self.selecting_accesses(*place, point, subscripts, &mut accesses)?;
            }
            // A compiler-derived release is no access of the construct table
            // [STOR-3, GRAM-13], and the other kinds compute from values the
            // function already holds.
            IrAnalysisInstruction::EntryContent { .. }
            | IrAnalysisInstruction::Release { .. }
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

    /// The reads that select `place`, before anything is done to it: the
    /// reference variable it is reached through, which holds the path that
    /// names it and which a rebinding replaces [REF-1]; the length each page
    /// step takes its extent from [REF-4]; and the bytes or the key set each
    /// subscript of a shared map selects its entry by [OP-4].
    fn selecting_accesses(
        &mut self,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let form = self.form;
        let ir_place = form
            .analysis
            .places
            .get(place.index())
            .ok_or_else(|| StateFailure(format!("place {} is not in the function", place.index())))?;
        for (position, step) in ir_place.steps.iter().enumerate() {
            match *step {
                IrStep::Referent => accesses.push(Access {
                    kind: AccessKind::Read,
                    place: Accessed::Path {
                        root: ir_place.base,
                        path: Vec::new(),
                    },
                    argument: None,
                }),
                IrStep::Page(_) => {
                    let paged = match self.place_naming(place, point, position)? {
                        Some(naming) => self.targets(&naming)?,
                        None => None,
                    };
                    let Some(mut paged) = paged else {
                        accesses.push(Access {
                            kind: AccessKind::Read,
                            place: Accessed::Unresolved {
                                within: Some(self.reachable_roots(place)),
                            },
                            argument: None,
                        });
                        continue;
                    };
                    for (_, path) in &mut paged {
                        path.push(Raw::Measure(CheckedMeasure::Length));
                    }
                    self.target_accesses(AccessKind::Read, &paged, subscripts, None, accesses)?;
                }
                IrStep::Index { offset, .. } if self.is_key(offset) => {
                    self.key_accesses(offset, subscripts, accesses)?;
                }
                IrStep::Index { .. }
                | IrStep::Field(_)
                | IrStep::Payload { .. }
                | IrStep::Deref
                | IrStep::Range { .. }
                | IrStep::All
                | IrStep::Measure(_) => {}
            }
        }
        Ok(())
    }

    /// Whether the subscript `offset` is a key of a shared map or its key
    /// set: every other subscript is a `u64` offset [OP-4]. A key's value
    /// has the type of the bytes it names.
    pub(super) fn is_key(&self, offset: IrValueId) -> bool {
        self.value_type(offset) != Some(CheckedType::Integer(IntegerType::U64))
    }

    /// The read of what the key or the key set `key` names.
    fn key_accesses(
        &mut self,
        key: IrValueId,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let named = match self.naming_of(key)? {
            Some(naming) => self.targets(&naming)?,
            None => None,
        };
        match named {
            Some(named) => self.target_accesses(AccessKind::Read, &named, subscripts, None, accesses),
            None => {
                accesses.push(Access {
                    kind: AccessKind::Read,
                    place: Accessed::Unresolved { within: None },
                    argument: None,
                });
                Ok(())
            }
        }
    }

    /// Every root the place `place` may reach.
    fn reachable_roots(&self, place: IrPlaceId) -> Vec<IrRootId> {
        let place = &self.form.analysis.places[place.index()];
        let mut roots = vec![place.base];
        roots.extend(place.possible_roots.iter().copied());
        roots
    }

    /// The accesses of one kind of each place `place` may name at `point`,
    /// with the reads that select it;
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
        self.selecting_accesses(place, point, subscripts, accesses)?;
        let Some(targets) = self.resolve_place(place, point)? else {
            let mut within = self.reachable_roots(place);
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
        targets: &[Target],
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
    /// actual paths substituted [EFF-5], a prelude storage row's included.
    /// A call whose row the state does not hold accesses every root its
    /// reference arguments may name.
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
        let Some(rows) = self.argument_rows(call, position, entries, subscripts)? else {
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
        for (root, paths) in rows {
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
    /// argument may name [EFF-5]; `None` where the argument's places are not
    /// known.
    fn argument_rows(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
        entries: &[Vec<CheckedEffectStep>],
        subscripts: Subscripts,
    ) -> Result<Option<ArgumentRows>, StateFailure> {
        let targets = match self.argument_naming(call, position)? {
            Some(naming) => self.targets(&naming)?,
            None => None,
        };
        let Some(targets) = targets else {
            return Ok(None);
        };
        let mut rows = Vec::with_capacity(targets.len());
        for target in &targets {
            rows.push((target.0, self.row_paths(call, entries, target, subscripts, None)?));
        }
        Ok(Some(rows))
    }

    /// The paths row entries name where their reference argument names
    /// `target`, the actual paths substituted [EFF-5]: below the whole
    /// argument, the whole argument itself where the row has no entry.
    /// `None` where one is not known.
    pub(super) fn row_paths(
        &mut self,
        call: &IrAnalysisCall,
        entries: &[Vec<CheckedEffectStep>],
        (root, base): &Target,
        subscripts: Subscripts,
        previous: Option<crate::ir::IrValueId>,
    ) -> Result<Option<Vec<Path>>, StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        if entries.is_empty() {
            return self.converted(*root, std::slice::from_ref(base), subscripts, previous);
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
        match substituted {
            Some(raws) => self.converted(*root, &raws, subscripts, previous),
            None => Ok(None),
        }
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
    let value = |declaration: crate::DeclarationId| {
        declarations
            .iter()
            .position(|candidate| *candidate == declaration)
            .and_then(|position| call.arguments.get(position))
            .map(|argument| Offset::Ir(argument.value))
    };
    steps
        .iter()
        .map(|step| {
            Some(match *step {
                CheckedEffectStep::Field(field) => Raw::Field(field),
                CheckedEffectStep::Deref => Raw::Deref,
                CheckedEffectStep::Payload { variant, field } => Raw::Payload { variant, field },
                CheckedEffectStep::Index(declaration) => Raw::Index(value(declaration)?),
                CheckedEffectStep::Page(declaration) => Raw::Page(value(declaration)?),
                CheckedEffectStep::Range { start, end } => Raw::Range {
                    start: value(start)?,
                    end: value(end)?,
                },
                CheckedEffectStep::Part(part) => Raw::Part(part),
                CheckedEffectStep::Measure(measure) => Raw::Measure(measure),
            })
        })
        .collect()
}
