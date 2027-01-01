//! The accesses of each instruction, defined once [GRAM-13]: the reads,
//! writes and consumptions its construct-table rows give, a call's being its
//! callee's declared row with the actual paths substituted [EFF-5]. Reaching
//! a place also reads what selects it: the reference variable it is reached
//! through [REF-1], the length a page takes its extent from [REF-4] and what
//! a shared map's key names [OP-4]; forming a reference to a segment or to
//! `all` reads the length it captures [REF-4], and one through a subscript
//! of a ring reads the place it names [REF-1]; naming a reference reads
//! each key set it depends on [PAR-1, SHARE-2]. A loop's write set [STATE-5]
//! and the overlap permission [PAR-1] read this one list.
//! An access through a reference that may name several places is one access of
//! all of them, a node of the state's graph of places.

use super::sides::Through;
use super::table::Subscripts;
use super::targets::{Offset, Placed, Raw, RawPath, Target};
use super::types::Named;
use super::values::{Path, Step};
use super::{Point, State, StateFailure};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrStep, IrValueId,
};
use crate::semantic::calls::Entries;
use crate::semantic::model::{CheckedEffectStep, CheckedMeasure, CheckedType, IntegerType};
use crate::semantic::place_graph::PlaceId;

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

/// The place an access names, or the places one of which it names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Accessed {
    /// The paths of a node of the state's graph, and the roots they lie in.
    Places { node: PlaceId, roots: Vec<IrRootId> },
    /// A place that is not resolved: within these roots, or anywhere where
    /// none are known. It overlaps every place of those roots [PAR-1].
    Unresolved { within: Option<Vec<IrRootId>> },
}

impl Accessed {
    /// Whether the place may lie in `root`.
    pub(crate) fn may_reach(&self, root: IrRootId) -> bool {
        match self {
            Self::Places { roots, .. } => roots.contains(&root),
            Self::Unresolved { within } => {
                within.as_ref().is_none_or(|roots| roots.contains(&root))
            }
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
    /// Where the pages among the places are found.
    pub(crate) through: Through,
}

/// Whether an access of `kind` is asked whether it reads a captured length.
/// A loop's write set keeps no read, and a length may be a value of the very
/// loop whose write set is being found.
const fn captures(kind: AccessKind, subscripts: Subscripts) -> bool {
    matches!((kind, subscripts), (AccessKind::Read, Subscripts::Classes))
}

impl State<'_> {
    /// Whether every path of `place` ends in a measure [TYPE-12].
    pub(crate) fn in_measure(&self, place: &Accessed) -> bool {
        let Accessed::Places { node, .. } = place else {
            return false;
        };
        self.places
            .arms(*node)
            .into_iter()
            .all(|arm| matches!(self.places.last(arm), Some((_, Step::Measure(_)))))
    }

    /// The accesses of the instruction at `point`, each subscript the
    /// value it captures; none for an instruction outside the analysis phase.
    pub(crate) fn accesses(&mut self, point: Point) -> Result<Vec<Access>, StateFailure> {
        self.accesses_with(point, Subscripts::Classes)
    }

    /// The accesses of the instruction at `point`, its subscripts as
    /// `subscripts` gives them.
    pub(super) fn accesses_with(
        &mut self,
        point: Point,
        subscripts: Subscripts,
    ) -> Result<Vec<Access>, StateFailure> {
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
                self.place_accesses(
                    AccessKind::Read,
                    *place,
                    point,
                    subscripts,
                    &[],
                    &mut accesses,
                )?;
            }
            IrAnalysisInstruction::Take { place, .. } => {
                self.place_accesses(
                    AccessKind::Consume,
                    *place,
                    point,
                    subscripts,
                    &[],
                    &mut accesses,
                )?;
            }
            IrAnalysisInstruction::Write {
                place,
                new_contents,
                ..
            } => {
                let written = new_contents
                    .iter()
                    .map(|write| write.root)
                    .collect::<Vec<_>>();
                self.place_accesses(
                    AccessKind::Write,
                    *place,
                    point,
                    subscripts,
                    &written,
                    &mut accesses,
                )?;
            }
            IrAnalysisInstruction::Rebind { root, .. }
            | IrAnalysisInstruction::Hold { root, .. } => {
                accesses.push(Access {
                    kind: AccessKind::Write,
                    place: self.accessed(*root, &[]),
                    argument: None,
                    through: Through::Itself,
                });
            }
            IrAnalysisInstruction::Call { call, .. }
            | IrAnalysisInstruction::ContextStart { call, .. } => {
                self.call_accesses(call, subscripts, &mut accesses)?
            }
            // Forming a reference reads what selects its referent and the
            // length a segment reference captures [REF-4], and the referent
            // where a ring's `head` decides its slot [REF-1].
            IrAnalysisInstruction::Borrow {
                place, reads_place, ..
            } => {
                if *reads_place {
                    self.place_accesses(
                        AccessKind::Read,
                        *place,
                        point,
                        subscripts,
                        &[],
                        &mut accesses,
                    )?;
                } else {
                    self.selecting_accesses(*place, point, subscripts, &mut accesses)?;
                }
                self.captured_length(*place, point, subscripts, &mut accesses)?;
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
    /// step takes its extent from [REF-4]; the bytes or the key set each
    /// subscript of a shared map selects its entry by [OP-4]; and the key sets
    /// that reference variable depends on [SHARE-2].
    fn selecting_accesses(
        &mut self,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let form = self.form;
        let ir_place = form.analysis.places.get(place.index()).ok_or_else(|| {
            StateFailure(format!("place {} is not in the function", place.index()))
        })?;
        self.dependency_accesses(place, point, subscripts, accesses)?;
        for (position, step) in ir_place.steps.iter().enumerate() {
            match *step {
                IrStep::Referent => accesses.push(Access {
                    kind: AccessKind::Read,
                    place: self.accessed(ir_place.base, &[]),
                    argument: None,
                    through: Through::Itself,
                }),
                IrStep::Page(_) => {
                    self.length_read(place, point, position, subscripts, accesses)?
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

    /// The length that forming a reference to the last run `place` selects
    /// reads: `s[i].len` for `&s[i]`, and `s.len`, which every write that can
    /// change the total covers, for `&s.all` [REF-4]. A direct access through
    /// the same selection captures no length and reads none [OP-4]. A base the
    /// state does not know may be a `Segments`, so its read is unresolved; a
    /// subscript of a known run selects an element.
    fn captured_length(
        &mut self,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let form = self.form;
        let steps = &form.analysis.places[place.index()].steps;
        let measured = match steps.last() {
            Some(IrStep::All) => steps.len() - 1,
            Some(IrStep::Index { .. }) => {
                let base = match self.place_naming(place, point, steps.len() - 1)? {
                    Some(naming) => self
                        .named_node(&naming, Subscripts::Unspecified)?
                        .and_then(|base| base.node),
                    None => None,
                };
                match base {
                    Some((_, Named::Value(CheckedType::Segments { .. }))) => steps.len(),
                    Some(_) => return Ok(()),
                    None => {
                        accesses.push(self.unresolved_read(place));
                        return Ok(());
                    }
                }
            }
            _ => return Ok(()),
        };
        self.length_read(place, point, measured, subscripts, accesses)
    }

    /// The read of the length of what the first `keep` steps of `place` name.
    fn length_read(
        &mut self,
        place: IrPlaceId,
        point: Point,
        keep: usize,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let measured = match self.place_naming(place, point, keep)? {
            Some(naming) => self.named_node(&naming, subscripts)?,
            None => None,
        };
        let Some(measured) = measured else {
            accesses.push(self.unresolved_read(place));
            return Ok(());
        };
        let length = self.below_node(
            measured,
            &[Raw::Measure(CheckedMeasure::Length)],
            subscripts,
        )?;
        self.placed_accesses(
            AccessKind::Read,
            &length,
            (None, Through::Place(place, point)),
            accesses,
        );
        Ok(())
    }

    /// A read somewhere in what `place` may reach.
    fn unresolved_read(&self, place: IrPlaceId) -> Access {
        Access {
            kind: AccessKind::Read,
            place: Accessed::Unresolved {
                within: Some(self.reachable_roots(place)),
            },
            argument: None,
            through: Through::Itself,
        }
    }

    /// Whether the subscript `offset` is a key of a shared map or its key
    /// set: every other subscript is a `u64` offset [OP-4]. A key's value
    /// has the type of the bytes it names.
    pub(crate) fn is_key(&self, offset: IrValueId) -> bool {
        self.value_type(offset) != Some(CheckedType::Integer(IntegerType::U64))
    }

    /// The read of what the key or the key set `key` names.
    pub(super) fn key_accesses(
        &mut self,
        key: IrValueId,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        let named = match self.naming_of(key)? {
            Some(naming) => self.named_node(&naming, subscripts)?,
            None => None,
        };
        match named {
            Some(named) => {
                self.placed_accesses(
                    AccessKind::Read,
                    &named,
                    (None, Through::Value(key)),
                    accesses,
                );
            }
            None => accesses.push(Access {
                kind: AccessKind::Read,
                place: Accessed::Unresolved { within: None },
                argument: None,
                through: Through::Itself,
            }),
        }
        Ok(())
    }

    /// Every root the place `place` may reach.
    fn reachable_roots(&self, place: IrPlaceId) -> Vec<IrRootId> {
        let place = &self.form.analysis.places[place.index()];
        let mut roots = vec![place.base];
        roots.extend(place.possible_roots.iter().copied());
        roots
    }

    /// The one place at `path` below `root`.
    pub(crate) fn accessed(&mut self, root: IrRootId, path: &[Step]) -> Accessed {
        Accessed::Places {
            node: self.places.path(root, path),
            roots: vec![root],
        }
    }

    /// The access of one kind of the places `place` may name at `point`, with
    /// the reads that select it; a root of `reached` that no resolved place
    /// lies in is accessed unresolved.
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
        // The length a run reference captured where it was formed or passed in
        // is a value of the reference, and reading it accesses no storage
        // [REF-4, MSR-1, EFF-1].
        if captures(kind, subscripts) && self.referent_measure_read(point, place)?.is_some() {
            return Ok(());
        }
        let Some(placed) = self.resolve_place(place, point, subscripts)? else {
            let mut within = self.reachable_roots(place);
            within.extend(reached.iter().copied());
            within.sort_unstable_by_key(|root| root.0);
            within.dedup();
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved {
                    within: Some(within),
                },
                argument: None,
                through: Through::Itself,
            });
            return Ok(());
        };
        let named = self.placed_accesses(
            kind,
            &placed,
            (None, Through::Place(place, point)),
            accesses,
        );
        let unnamed = self.unnamed_roots(&named, reached);
        if !unnamed.is_empty() {
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved {
                    within: Some(unnamed),
                },
                argument: None,
                through: Through::Itself,
            });
        }
        Ok(())
    }

    /// Adds the access of `kind` of the places `placed` holds, and the one of
    /// those with no path within their roots, of the call argument `argument`
    /// where it is one, reached through `through`; the roots they lie in.
    fn placed_accesses(
        &self,
        kind: AccessKind,
        placed: &Placed,
        (argument, through): (Option<u32>, Through),
        accesses: &mut Vec<Access>,
    ) -> Vec<IrRootId> {
        let mut named = Vec::new();
        if let Some((node, _)) = placed.node {
            named = self.places.roots(node);
            accesses.push(Access {
                kind,
                place: Accessed::Places {
                    node,
                    roots: named.clone(),
                },
                argument,
                through,
            });
        }
        if !placed.unresolved.is_empty() {
            named.extend(placed.unresolved.iter().copied());
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved {
                    within: Some(placed.unresolved.clone()),
                },
                argument,
                through,
            });
        }
        named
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
        let known = call.arguments.len() == callee.parameter_declarations.len();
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
                through: Through::Itself,
            };
            if !known {
                accesses.push(unknown(AccessKind::Read));
                if reference.written {
                    accesses.push(unknown(AccessKind::Write));
                }
                continue;
            }
            match call.row(callee, position, Entries::Reads) {
                Some(entries) => {
                    if !entries.is_empty() {
                        self.row_accesses(
                            AccessKind::Read,
                            call,
                            position,
                            &entries,
                            subscripts,
                            accesses,
                        )?;
                    }
                }
                None => accesses.push(unknown(AccessKind::Read)),
            }
            if !reference.written {
                continue;
            }
            let entries = call
                .row(callee, position, Entries::Writes)
                .unwrap_or_default();
            let reached = self.row_accesses(
                AccessKind::Write,
                call,
                position,
                &entries,
                subscripts,
                accesses,
            )?;
            let unnamed = self.unnamed_roots(&reached, &reference.roots);
            if !unnamed.is_empty() {
                accesses.push(Access {
                    place: Accessed::Unresolved {
                        within: Some(unnamed),
                    },
                    ..unknown(AccessKind::Write)
                });
            }
        }
        Ok(())
    }

    /// The roots of `possible`, those the function lists for an access, that
    /// it may reach beside the roots `named` of its resolved places. The
    /// value of a reference names every place it may name at the access, and
    /// its variable names others only elsewhere; but the state of an atomic
    /// target may be another target's too.
    fn unnamed_roots(&self, named: &[IrRootId], possible: &[IrRootId]) -> Vec<IrRootId> {
        let held = |root: &IrRootId| self.graph.held_states.contains(root);
        let shared = named.iter().any(held);
        possible
            .iter()
            .filter(|root| named.is_empty() || (shared && held(root) && !named.contains(root)))
            .copied()
            .collect()
    }

    /// The accesses of one kind a reference argument's row entries give, the
    /// actual paths substituted [EFF-5]: one for each entry, below the places
    /// the argument may name, or one of those whole where the row has no
    /// entry; and the roots they lie in.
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
        let reached = (
            argument,
            call.arguments
                .get(position)
                .map_or(Through::Itself, |argument| Through::Value(argument.value)),
        );
        let placed = match self.argument_naming(call, position)? {
            Some(naming) => self.named_node(&naming, subscripts)?,
            None => None,
        };
        let Some(placed) = placed else {
            let within = call
                .arguments
                .get(position)
                .and_then(|argument| argument.reference.as_ref())
                .map(|reference| reference.roots.clone());
            accesses.push(Access {
                kind,
                place: Accessed::Unresolved { within },
                argument,
                through: Through::Itself,
            });
            return Ok(Vec::new());
        };
        if entries.is_empty() {
            return Ok(self.placed_accesses(kind, &placed, reached, accesses));
        }
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        let substituted = entries
            .iter()
            .map(|entry| substitute(call, &callee.parameter_declarations, entry))
            .collect::<Option<Vec<_>>>();
        let Some(substituted) = substituted else {
            // An entry that is not known may be any place the argument names.
            let mut roots = placed
                .node
                .map_or_else(Vec::new, |(node, _)| self.places.roots(node));
            roots.extend(placed.unresolved);
            let unknown = Placed {
                node: None,
                unresolved: roots,
            };
            return Ok(self.placed_accesses(kind, &unknown, reached, accesses));
        };
        let captured = match call.arguments.get(position) {
            Some(argument) if captures(kind, subscripts) => self
                .reference_measure(argument.value, CheckedMeasure::Length)?
                .is_some(),
            _ => false,
        };
        let mut named = Vec::new();
        for below in &substituted {
            let entry = self.below_node(placed.clone(), below, subscripts)?;
            // A run parameter's `len` is its argument's own [EFF-1, REF-4].
            let mut none = Vec::new();
            let accesses =
                if captured && matches!(below.as_slice(), [Raw::Measure(CheckedMeasure::Length)]) {
                    &mut none
                } else {
                    &mut *accesses
                };
            named = self.placed_accesses(kind, &entry, reached, accesses);
        }
        Ok(named)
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
        previous: Option<crate::ir::IrValueId>,
    ) -> Result<Option<Vec<Path>>, StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        if entries.is_empty() {
            return self.converted(*root, std::slice::from_ref(base), previous);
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
            Some(raws) => self.converted(*root, &raws, previous),
            None => Ok(None),
        }
    }

    /// The entries of the row `row` of a call for the argument at `position`,
    /// the actual values substituted; `None` where one is not known, and none
    /// where the row names the whole argument.
    pub(super) fn row_entries(
        &self,
        call: &IrAnalysisCall,
        position: usize,
        row: Entries,
    ) -> Result<Option<Vec<RawPath>>, StateFailure> {
        let callee = self
            .callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        Ok(call
            .row(callee, position, row)
            .unwrap_or_default()
            .iter()
            .map(|entry| substitute(call, &callee.parameter_declarations, entry))
            .collect())
    }

    /// Each raw path below `root` converted; `None` where one is not known.
    fn converted(
        &mut self,
        root: IrRootId,
        raws: &[RawPath],
        previous: Option<crate::ir::IrValueId>,
    ) -> Result<Option<Vec<Path>>, StateFailure> {
        let start = self.root_named(root)?;
        let mut paths = Vec::with_capacity(raws.len());
        for raw in raws {
            match self.convert(start, raw, previous)? {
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
