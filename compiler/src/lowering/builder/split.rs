//! Actualization of a permitted counted loop [PAR-2 candidate]: the loop
//! becomes a recursive split of its own index range.
//!
//! # What is emitted
//!
//! For either a reduction
//! `let a = INIT; for @l (i in lo..hi) { … set a = a (+) e … }` or an
//! independently proved map `for @l (i in lo..hi) { set out[i] = e; }`, this
//! builds two synthesized functions and replaces the loop site with one
//! instruction:
//!
//! ```text
//! chunk(seed, lo, hi, captures…)   the loop itself; reduction seed/result is
//!                                  the accumulator, map seed/result is Unit
//! split(seed, lo, hi, captures…, budget)
//!                                  hi <= lo         -> seed
//!                                  budget 0 or thin -> chunk(seed, lo, hi, …)
//!                                  otherwise        -> reduction: split left
//!                                                      (+) split right
//!                                                   -> map: split both, join,
//!                                                      return Unit
//! ```
//!
//! and at the site, one call: `split(seed, lo, hi, captures…, allowance)` in
//! the overlapped world, `chunk(seed, lo, hi, captures…)` in the sequential
//! one. A reduction's incoming accumulator folds into the leftmost chunk
//! rather than being recombined afterwards, so the fold's leaf order is the
//! source's own. A map's Unit return is ignored; the join makes its captured
//! stores complete. In both forms the sequential world's call is the loop
//! exactly.
//!
//! # Why the leaf is the loop and never one iteration
//!
//! Splitting to width one is the shape a hand-written recursion has, and
//! emitting it from a loop is a pessimization no worker count recovers: it
//! costs the body the vectorization and unrolling the loop gave it, and pays
//! `2N-1` activations for `N` iterations. Measured against the plain loop on
//! this machine: 7.6x slower on a two-operation body, 3.6x on an
//! eight-operation one, at every worker count from zero to eight. Bottoming
//! out in the loop over a subrange keeps the body's own optimization inside
//! the chunk and measured 3.1x at ten lanes on the same probe.
//!
//! # Why the runtime chooses the grain
//!
//! Every admitted reduction combine is exactly associative on its type's
//! complete value set, so its value does not depend on the combination tree.
//! An independent map has no value to combine: its proof says distinct
//! iterations write disjoint elements, and the `Unit` result exists only to
//! carry the ordinary worker join. Those are the two reasons the *number* of
//! chunks may depend on the span, the lane count, and what this lane is already
//! doing — asked once per loop entry, never per iteration.
//!
//! [`assign_weights`] prices the emitted IR of the chunk and the functions it
//! calls. Available captured extents replace fixed inner-loop factors; unknown
//! work retains the static estimate. No program name or writer annotation
//! selects a price.
//!
//! # What declines, and loudly
//!
//! A lane frame is bounded ([`LANE_FRAME_BYTES`]), and a split whose frame exceeds
//! it would have every lane acquisition refused forever: the program would pay the
//! splitter's calls and never overlap anything. That is exactly the silent
//! sequentialization the ledger exists to prevent, so the frame is measured
//! here, at compile time, and a loop that does not fit declines with a line
//! naming the width. Every decline in [`Decline`] is reported the same way.

use std::{cell::RefCell, collections::HashMap};

use crate::semantic::{LoopActualization, LoopCombine};
use crate::target::LANE_FRAME_BYTES;
use crate::{
    IrAddressed, IrBlock, IrBlockId, IrBooleanOperation, IrConstant, IrEnumType, IrFunction,
    IrInstruction, IrIntegerOperation, IrMatchTarget, IrOperation, IrOverlap, IrSynthesis,
    IrTerminator, IrType, IrValueId, LoweringFailure, NodePath,
};

use super::{IrBuilder, LoweringContext};

const U64: IrType = IrType::Integer {
    width: 64,
    signed: false,
};

/// The widest scalar the backend puts in a frame, and so the alignment every
/// frame field is conservatively charged.
const FRAME_FIELD_ALIGN: u64 = 8;

/// The type every shift amount carries in this IR.
const SHIFT_AMOUNT: IrType = IrType::Integer {
    width: 32,
    signed: false,
};

/// Why one permitted loop was not actualized.
///
/// Each variant is a property of the *emitted shape*, never of the judgment:
/// the permission holds in every one of them, and a later version that emits a
/// wider shape actualizes them without the rule moving.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Decline {
    /// The lane frame the splitter would need exceeds [`LANE_FRAME_BYTES`], so
    /// every lane acquisition would be refused and the split would never overlap.
    FrameTooWide { bytes: u64, captures: usize },
    /// The accumulator carries stable storage, so its value at the site is an
    /// address into this activation's frame rather than the value to fold.
    AccumulatorAddressed,
}

impl Decline {
    fn reason(self) -> String {
        match self {
            Self::FrameTooWide { bytes, captures } => format!(
                "the lane frame does not fit its {LANE_FRAME_BYTES}-byte runtime slot; the conservative estimate is {bytes} bytes over {captures} captured bindings, so no lane could ever be granted"
            ),
            Self::AccumulatorAddressed => {
                "the accumulator is borrowed, so its site value is an address rather than the value to fold".to_owned()
            }
        }
    }
}

/// The synthesized functions of one lowering, and the ledger of what it did
/// with each permitted loop.
///
/// Ordinals are handed out before a function is built, because the splitter
/// calls itself: a reservation returns the ordinal and the finished body is
/// filed under it afterwards. The cell is shared rather than threaded through
/// every rewrite because a permitted loop can contain another one, and an
/// inner chunk's helpers are filed while its outer function is still being
/// completed.
#[derive(Debug, Default)]
pub(crate) struct Synthesis {
    /// Where the synthesized functions start: the source function count, since
    /// they are appended after every source function.
    base: u32,
    functions: Vec<Option<IrFunction>>,
    /// How many helpers each source function has synthesized,
    /// which numbers the next one's symbol within that function alone.
    local: HashMap<String, u32>,
    ledger: Vec<String>,
    /// Observe construction, including work a later refusal used to discard.
    #[cfg(test)]
    pub(in crate::lowering) candidate_constructions: usize,
}

impl Synthesis {
    /// Report a placement or storage boundary once, including when adjacent
    /// pair recovery or another physical instance reaches the same boundary.
    pub(in crate::lowering) fn note_narrowing(&mut self, line: String) {
        if !self.ledger.contains(&line) {
            self.ledger.push(line);
        }
    }

    /// Notes one actualization ledger line.
    pub(in crate::lowering) fn note(&mut self, line: String) {
        self.ledger.push(line);
    }

    /// How many actualization ledger lines are noted.
    pub(in crate::lowering) const fn noted(&self) -> usize {
        self.ledger.len()
    }

    /// Notes one actualization ledger line before the lines from `at` on.
    pub(in crate::lowering) fn note_at(&mut self, at: usize, line: String) {
        self.ledger.insert(at.min(self.ledger.len()), line);
    }

    pub(crate) fn new(base: u32) -> Self {
        Self {
            base,
            functions: Vec::new(),
            local: HashMap::new(),
            ledger: Vec::new(),
            #[cfg(test)]
            candidate_constructions: 0,
        }
    }

    /// Reserves one synthesized helper of `parent`: its ordinal,
    /// and the stable part of its symbol, which numbers it among `parent`'s
    /// own, so that an unchanged function's helpers keep their symbols when
    /// another function gains or loses a split [MOD-8].
    pub(in crate::lowering) fn reserve(
        &mut self,
        parent: &str,
    ) -> Result<(u32, String), LoweringFailure> {
        let ordinal = u32::try_from(self.functions.len())
            .ok()
            .and_then(|offset| self.base.checked_add(offset))
            .ok_or(LoweringFailure::CounterOverflow)?;
        let local = self.local.entry(parent.to_owned()).or_insert(0);
        let name = format!("{parent}.{local}");
        *local = local
            .checked_add(1)
            .ok_or(LoweringFailure::CounterOverflow)?;
        self.functions.push(None);
        Ok((ordinal, name))
    }

    pub(in crate::lowering) fn file(
        &mut self,
        ordinal: u32,
        function: IrFunction,
    ) -> Result<(), LoweringFailure> {
        let slot = ordinal
            .checked_sub(self.base)
            .and_then(|offset| self.functions.get_mut(offset as usize))
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        if slot.replace(function).is_some() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        Ok(())
    }

    /// The synthesized functions in ordinal order, and the ledger lines.
    pub(crate) fn finish(self) -> Result<(Vec<IrFunction>, Vec<String>), LoweringFailure> {
        let functions = self
            .functions
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        Ok((functions, self.ledger))
    }
}

impl<'program> IrBuilder<'program> {
    /// The recursive range splitter, whose two halves are one ordinary overlap
    /// group.
    ///
    /// The group here is produced by this lowering, not judged: it actualizes
    /// the loop's own permission, and there is no pair of source statements for
    /// the window judgment to have looked at. Everything downstream — the
    /// lane acquisition, the frame, the thunk, the deque, and the join — is
    /// the machinery a permitted pair already uses, unchanged.
    #[allow(clippy::too_many_arguments)]
    fn build_splitter(
        context: LoweringContext<'program>,
        (ordinal, name): (u32, &str),
        chunk: u32,
        actualization: LoopActualization,
        result_type: IrType,
        capture_types: &[IrType],
        indexed: &[crate::ir::IrIndexedReduction],
    ) -> Result<IrFunction, LoweringFailure> {
        let mut builder = IrBuilder::new(context, result_type)?;
        let seed = builder.new_parameter(result_type)?;
        let lower = builder.new_parameter(U64)?;
        let upper = builder.new_parameter(U64)?;
        let captures = capture_types
            .iter()
            .map(|ty| builder.new_parameter(*ty))
            .collect::<Result<Vec<_>, _>>()?;
        let budget = builder.new_parameter(U64)?;

        let (empty_block, _) = builder.new_block(&[])?;
        let (nonempty, _) = builder.new_block(&[])?;
        let (leaf, _) = builder.new_block(&[])?;
        let (halve, _) = builder.new_block(&[])?;

        // **`hi <= lo` before any width arithmetic.** An inverted range whose
        // width is computed first wraps to something near 2^64 and splits a
        // range that does not exist; the loop it stands for runs zero times.
        let nonempty_guard = builder.define(
            IrType::Bool,
            IrOperation::Integer {
                operation: IrIntegerOperation::Less,
                operand_type: U64,
                arguments: vec![lower, upper],
            },
        )?;
        builder.branch(nonempty_guard, nonempty, empty_block)?;

        // An empty range folds or writes nothing, so its incoming value — the
        // accumulator for a reduction, Unit for a map — arrives unchanged.
        builder.current = Some(empty_block);
        builder.terminate(IrTerminator::Return {
            value: seed,
            drops: Vec::new(),
        })?;

        // Two ways to reach the leaf: the allowance is spent, or the range is
        // too thin to halve into two nonempty halves.
        builder.current = Some(nonempty);
        let width = builder.define(
            U64,
            IrOperation::Integer {
                operation: IrIntegerOperation::SubtractWrap,
                operand_type: U64,
                arguments: vec![upper, lower],
            },
        )?;
        let one = builder.define(
            U64,
            IrOperation::Constant(IrConstant::Integer { ty: U64, bits: 1 }),
        )?;
        let zero = builder.define(
            U64,
            IrOperation::Constant(IrConstant::Integer { ty: U64, bits: 0 }),
        )?;
        let affordable = builder.define(
            IrType::Bool,
            IrOperation::Integer {
                operation: IrIntegerOperation::Less,
                operand_type: U64,
                arguments: vec![zero, budget],
            },
        )?;
        let divisible = builder.define(
            IrType::Bool,
            IrOperation::Integer {
                operation: IrIntegerOperation::Less,
                operand_type: U64,
                arguments: vec![one, width],
            },
        )?;
        let splittable = builder.define(
            IrType::Bool,
            IrOperation::Boolean {
                operation: crate::IrBooleanOperation::And,
                arguments: vec![affordable, divisible],
            },
        )?;
        builder.branch(splittable, halve, leaf)?;

        builder.current = Some(leaf);
        let mut leaf_arguments = vec![seed, lower, upper];
        leaf_arguments.extend(captures.iter().copied());
        let result = builder.define(
            result_type,
            IrOperation::Call {
                function: chunk,
                arguments: leaf_arguments,
            },
        )?;
        builder.terminate(IrTerminator::Return {
            value: result,
            drops: Vec::new(),
        })?;

        builder.current = Some(halve);
        // A shift amount is `u32` throughout the IR, so the halving carries its
        // own constant rather than reusing the `u64` one above.
        let one_bit = builder.define(
            SHIFT_AMOUNT,
            IrOperation::Constant(IrConstant::Integer {
                ty: SHIFT_AMOUNT,
                bits: 1,
            }),
        )?;
        let half = builder.define(
            U64,
            IrOperation::Integer {
                operation: IrIntegerOperation::ShiftRightWrap,
                operand_type: U64,
                arguments: vec![width, one_bit],
            },
        )?;
        let middle = builder.define(
            U64,
            IrOperation::Integer {
                operation: IrIntegerOperation::AddWrap,
                operand_type: U64,
                arguments: vec![lower, half],
            },
        )?;
        let remaining = builder.define(
            U64,
            IrOperation::Integer {
                operation: IrIntegerOperation::SubtractWrap,
                operand_type: U64,
                arguments: vec![budget, one],
            },
        )?;
        // A reduction sends the incoming accumulator left and the identity
        // right, preserving `seed, e0, e1, …` as the tree's leaf order. An
        // independent map sends the same Unit token both ways: it carries no
        // source value, but the two calls still form the ordinary overlap group
        // whose join completes every disjoint store before this helper returns.
        let right_seed = match actualization {
            LoopActualization::IndependentMap => seed,
            LoopActualization::Reduction { combine, .. } => {
                builder.identity_value(combine, result_type)?
            }
        };
        let mut left_captures = captures.clone();
        let mut right_captures = captures.clone();
        let mut split_captures = Vec::new();
        for root in indexed {
            if split_captures.contains(&root.capture) {
                continue;
            }
            split_captures.push(root.capture);
            let private_type = if let Some(block) = &root.root {
                IrType::Address(
                    IrAddressed::of(block.block_type)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                )
            } else {
                root.private_type()
            };
            let slice = captures[root.capture];
            let length = builder.define(U64, IrOperation::SliceMeasure { slice })?;
            let half_cells = builder.define(
                U64,
                IrOperation::Integer {
                    operation: IrIntegerOperation::ShiftRightWrap,
                    operand_type: U64,
                    arguments: vec![length, one_bit],
                },
            )?;
            left_captures[root.capture] = builder.define(
                capture_types[root.capture],
                IrOperation::IndexedRange {
                    private_type,
                    slice,
                    start: zero,
                    end: half_cells,
                },
            )?;
            right_captures[root.capture] = builder.define(
                capture_types[root.capture],
                IrOperation::IndexedRange {
                    private_type,
                    slice,
                    start: half_cells,
                    end: length,
                },
            )?;
        }
        let mut left_arguments = vec![seed, lower, middle];
        left_arguments.extend(left_captures);
        left_arguments.push(remaining);
        let left = builder.define(
            result_type,
            IrOperation::Call {
                function: ordinal,
                arguments: left_arguments,
            },
        )?;
        let mut right_arguments = vec![right_seed, middle, upper];
        right_arguments.extend(right_captures);

        right_arguments.push(remaining);
        let right = builder.define(
            result_type,
            IrOperation::Call {
                function: ordinal,
                arguments: right_arguments,
            },
        )?;
        // Left before right, always. A reduction combines in source order; a
        // map only needs the join and may return either identical Unit token.
        let result = match actualization {
            LoopActualization::IndependentMap => right,
            LoopActualization::Reduction { combine, .. } => {
                builder.combine_values(combine, result_type, left, right)?
            }
        };
        builder.terminate(IrTerminator::Return {
            value: result,
            drops: Vec::new(),
        })?;

        builder.finish(
            splitter_symbol(name),
            vec![IrOverlap {
                members: vec![left, right],
            }],
            Some(IrSynthesis::Splitter),
        )
    }

    /// Materializes the combine's identity element.
    fn identity_value(
        &mut self,
        combine: LoopCombine,
        ty: IrType,
    ) -> Result<IrValueId, LoweringFailure> {
        let identity = identity(combine, ty).ok_or(LoweringFailure::InvalidCheckedProgram)?;
        self.define(ty, IrOperation::Constant(identity))
    }

    /// One application of the admitted combine.
    fn combine_values(
        &mut self,
        combine: LoopCombine,
        ty: IrType,
        left: IrValueId,
        right: IrValueId,
    ) -> Result<IrValueId, LoweringFailure> {
        let operation = match operation(combine) {
            Ok(operation) => IrOperation::Integer {
                operation,
                operand_type: ty,
                arguments: vec![left, right],
            },
            Err(operation) => IrOperation::Boolean {
                operation,
                arguments: vec![left, right],
            },
        };
        self.define(ty, operation)
    }

    /// A two-way branch on a `Bool`, the shape every guard in this module uses.
    fn branch(
        &mut self,
        condition: IrValueId,
        when_true: IrBlockId,
        when_false: IrBlockId,
    ) -> Result<(), LoweringFailure> {
        self.terminate(IrTerminator::Match {
            scrutinee: condition,
            enum_type: IrEnumType::Bool,
            targets: vec![
                IrMatchTarget {
                    tag: 1,
                    block: when_true,
                },
                IrMatchTarget {
                    tag: 0,
                    block: when_false,
                },
            ],
        })
    }
}

/// Today's splitter of a split whose chunk is physical function `chunk`,
/// as [`IrBuilder::build_splitter`] builds it for a function named
/// `function_name`.
#[allow(clippy::too_many_arguments)]
pub(in crate::lowering) fn splitter<'program>(
    context: LoweringContext<'program>,
    ordinal_name: (u32, &str),
    chunk: u32,
    actualization: LoopActualization,
    result_type: IrType,
    capture_types: &[IrType],
    indexed: &[crate::ir::IrIndexedReduction],
) -> Result<IrFunction, LoweringFailure> {
    IrBuilder::build_splitter(
        context,
        ordinal_name,
        chunk,
        actualization,
        result_type,
        capture_types,
        indexed,
    )
}

/// Removes what `function`, a chunk, does not use, and says which of its
/// captures it does: `retained` are captures its caller uses, and its entry's
/// first `reconstruction_count` instructions rebuild captures.
pub(in crate::lowering) fn used_captures(
    function: &mut IrFunction,
    reconstruction_count: usize,
    retained: &[IrValueId],
) -> Result<Vec<bool>, LoweringFailure> {
    let mut roots = function.parameters[..3]
        .iter()
        .map(|(value, _)| *value)
        .collect::<Vec<_>>();
    roots.extend_from_slice(retained);
    let needed = super::parameters::prune_block_parameters(function, reconstruction_count, &roots)?;
    Ok(function.parameters[3..]
        .iter()
        .map(|(value, _)| needed[value.index()])
        .collect())
}

/// Leaves only the captures `used` marks in the interface of `function`, a
/// chunk that uses no other.
pub(in crate::lowering) fn keep_captures(
    function: &mut IrFunction,
    used: &[bool],
) -> Result<(), LoweringFailure> {
    let captures = function.parameters.split_off(3);
    if captures.len() != used.len() {
        return Err(LoweringFailure::InvalidCheckedProgram);
    }
    for ((value, ty), used) in captures.into_iter().zip(used) {
        if *used {
            function.parameters.push((value, ty));
        } else {
            function
                .readonly_reference_parameters
                .retain(|readonly| *readonly != value);
        }
    }
    Ok(())
}

/// The emitted operation of one admitted combine, as either half of the IR's
/// operation space.
pub(in crate::lowering) const fn operation(
    combine: LoopCombine,
) -> Result<IrIntegerOperation, IrBooleanOperation> {
    match combine {
        LoopCombine::AddWrap => Ok(IrIntegerOperation::AddWrap),
        LoopCombine::AddSaturating => Ok(IrIntegerOperation::AddSaturating),
        LoopCombine::MultiplyWrap => Ok(IrIntegerOperation::MultiplyWrap),
        LoopCombine::BitAnd => Ok(IrIntegerOperation::BitAnd),
        LoopCombine::BitOr => Ok(IrIntegerOperation::BitOr),
        LoopCombine::BitXor => Ok(IrIntegerOperation::BitXor),
        LoopCombine::Minimum => Ok(IrIntegerOperation::Minimum),
        LoopCombine::Maximum => Ok(IrIntegerOperation::Maximum),
        LoopCombine::And => Err(IrBooleanOperation::And),
        LoopCombine::Or => Err(IrBooleanOperation::Or),
        LoopCombine::ExclusiveOr => Err(IrBooleanOperation::ExclusiveOr),
    }
}

/// The two-sided identity of one combine at one accumulator type: the value the
/// right half of a split starts from.
///
/// `identity (+) x` and `x (+) identity` are both `x` for every entry, which is
/// what makes seeding a chunk legal at all. The table is total over the
/// admitted set, and every integer entry is that type's own extreme rather than
/// a width-independent constant, so widening the set has to extend it here.
pub(in crate::lowering) const fn identity(combine: LoopCombine, ty: IrType) -> Option<IrConstant> {
    let (width, signed) = match ty {
        IrType::Integer { width, signed } => (width, signed),
        IrType::Bool => {
            return match combine {
                LoopCombine::And => Some(IrConstant::Bool(true)),
                LoopCombine::Or | LoopCombine::ExclusiveOr => Some(IrConstant::Bool(false)),
                _ => None,
            };
        }
        _ => return None,
    };
    if !matches!(width, 8 | 16 | 32 | 64) {
        return None;
    }
    let all_ones = if width == 64 {
        u64::MAX
    } else {
        (1_u64 << width) - 1
    };
    let sign_bit = 1_u64 << (width - 1);
    Some(IrConstant::Integer {
        ty,
        bits: match combine {
            LoopCombine::AddWrap | LoopCombine::BitOr | LoopCombine::BitXor => 0,
            LoopCombine::AddSaturating if !signed => 0,
            LoopCombine::AddSaturating => return None,
            LoopCombine::MultiplyWrap => 1,
            LoopCombine::BitAnd => all_ones,
            LoopCombine::Minimum if signed => sign_bit - 1,
            LoopCombine::Minimum => all_ones,
            LoopCombine::Maximum if signed => sign_bit,
            LoopCombine::Maximum => 0,
            LoopCombine::And | LoopCombine::Or | LoopCombine::ExclusiveOr => return None,
        },
    })
}

/// One actualization ledger line about the loop at `node_path` in the
/// function named `function_name`.
pub(in crate::lowering) fn split_line(
    function_name: &str,
    node_path: &NodePath,
    detail: &str,
) -> String {
    let path = node_path
        .components()
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(".");
    format!("PAR split       {function_name}  loop at {path}  {detail}")
}

/// What the ledger says of a loop not split because its frame, estimated at
/// `bytes` over `captures` captured bindings, does not fit the lane.
pub(in crate::lowering) fn frame_decline_detail(bytes: u64, captures: usize) -> String {
    format!(
        "declined: {}",
        Decline::FrameTooWide { bytes, captures }.reason()
    )
}

/// What the ledger says of a loop not split because an indexed family's
/// root path steps below an enum payload.
pub(in crate::lowering) fn payload_family_decline_detail() -> String {
    "declined: indexed private blocks require a struct-field root path".to_owned()
}

/// What the ledger says of a loop not split because its body writes a cell
/// two iterations may share by no update the split knows.
pub(in crate::lowering) fn undescribed_split_decline_detail() -> String {
    "declined: the body updates storage its iterations share in no form a split recombines"
        .to_owned()
}

/// What the ledger says of a loop not split because its iterations select
/// entries to write in a map they share, which may move its other entries.
pub(in crate::lowering) fn entered_map_decline_detail() -> String {
    "declined: an iteration selects entries to write in a map the others use".to_owned()
}

/// What the ledger says of a loop not split because an iteration loads early
/// what another may replace, as `why` says.
pub(in crate::lowering) fn early_load_decline_detail(why: &str) -> String {
    format!("declined: {why} in another iteration")
}

/// What the ledger says of a loop not split because a loop around it is, and
/// its own split would first read what another iteration of that loop may
/// write, as `why` says.
pub(in crate::lowering) fn early_read_decline_detail(why: &str) -> String {
    format!("declined: {why} in another iteration of a loop split around it")
}

/// What the ledger says of a split loop one of whose calls enters the
/// sequential clone of its callee, as `why` says.
pub(in crate::lowering) fn sequential_call_detail(why: &str) -> String {
    format!("a call in it runs in order: {why} in another iteration")
}

/// What the ledger says of a reduction not split because its accumulator is
/// kept in a slot of the frame.
pub(in crate::lowering) fn accumulator_decline_detail() -> String {
    format!("declined: {}", Decline::AccumulatorAddressed.reason())
}

/// What the ledger says of a loop split over `captures` captured bindings.
pub(in crate::lowering) fn split_detail(
    actualization: LoopActualization,
    captures: usize,
) -> String {
    let captured = if captures == 1 { "binding" } else { "bindings" };
    match actualization {
        LoopActualization::IndependentMap => {
            format!("split independent map over {captures} captured {captured}")
        }
        LoopActualization::Reduction { combine, .. } => format!(
            "split under {} over {captures} captured {captured}",
            combine.spelling()
        ),
    }
}

/// The symbols the two synthesized halves are emitted under, by the source
/// function they came from and their number among its helpers.
///
/// Both live in the `wf__par_` namespace [FORM-3] puts out of reach of every
/// source IDENT, so a synthesized function can never collide with a declared
/// one.
pub(in crate::lowering) fn splitter_symbol(name: &str) -> String {
    format!("_par_split_{name}")
}

pub(in crate::lowering) fn chunk_symbol(name: &str) -> String {
    format!("_par_chunk_{name}")
}

/// A conservative upper bound on what one value of this type costs in a lane
/// frame.
///
/// Every field is charged its own size rounded up to the widest scalar a frame
/// holds, which is what the emitted struct's own layout does for the scalar and
/// pointer types a call passes. Aggregates are charged field by field. An
/// analysis-phase type has no frame representation and is an invalid program.
/// The conservative frame estimate of a split whose seed and result are of
/// `result_type`, over captures of `captures`' types:
/// `{ seed, lo, hi, captures…, budget, result }`, each field charged its own
/// size rounded up to the widest scalar the backend puts in a frame.
pub(in crate::lowering) fn frame_estimate(
    result_type: IrType,
    captures: impl Iterator<Item = IrType>,
) -> Result<u64, LoweringFailure> {
    let mut bytes = 3 * FRAME_FIELD_ALIGN + 2 * frame_bytes(result_type)?;
    for ty in captures {
        bytes = bytes.saturating_add(frame_bytes(ty)?);
    }
    Ok(bytes)
}

fn frame_bytes(ty: IrType) -> Result<u64, LoweringFailure> {
    let raw = match ty {
        IrType::Unit | IrType::Bool => 1,
        IrType::Integer { width, .. } | IrType::Float { width } => u64::from(width).div_ceil(8),
        // A descriptor is a pointer and a length; a borrow and a box handle
        // are one pointer each.
        IrType::Buffer { .. } | IrType::Segments { .. } | IrType::Range { .. } | IrType::KeySet => {
            2 * FRAME_FIELD_ALIGN
        }
        IrType::Entries { .. } | IrType::Run { .. } => 3 * FRAME_FIELD_ALIGN,
        IrType::EntriesReference { .. } => 4 * FRAME_FIELD_ALIGN,
        IrType::Address(_) | IrType::RuntimeBoxPayload { .. } => FRAME_FIELD_ALIGN,
        // Aggregates trigger capture selection and the final exact-layout
        // query; a conservative fit retains its established capture interface.
        IrType::Nominal(_) | IrType::Array { .. } | IrType::Window { .. } => LANE_FRAME_BYTES,
        IrType::Checked(_) => return Err(LoweringFailure::InvalidCheckedProgram),
    };
    Ok(raw.div_ceil(FRAME_FIELD_ALIGN) * FRAME_FIELD_ALIGN)
}

/// Fills in every [`IrOperation::LoopSplit`]'s static fallback and available
/// runtime extent estimate, once every function of the program exists.
///
/// The weight is a cost estimate over the emitted IR: the instructions of the
/// chunk, each charged more the deeper it sits inside a loop, plus the same
/// estimate for what the chunk calls, to a bounded depth. It reads no name, no
/// signature, and no source shape, and it feeds nothing but the runtime
/// allowance. The runtime estimate then substitutes available counted extents
/// through helper arguments, distinguishing a 17-element row from a
/// 1024-element row without changing either loop body. Unknown extents keep
/// this static price; no universal grain plateau is established. Each
/// function's whole static weight is returned for call-offer grain.
pub(crate) fn assign_weights(functions: &mut [IrFunction]) -> Vec<u64> {
    let costs: Vec<Cost> = functions.iter().map(cost).collect();
    let mut total: Vec<u64> = costs.iter().map(|cost| cost.instructions).collect();
    // Three rounds of substitution, so a chunk's weight sees its callees, their
    // callees, and theirs. Recursion is bounded by the same count rather than
    // by a cycle test: an estimate does not need a fixed point.
    for _ in 0..3 {
        let previous = total.clone();
        for (ordinal, weight) in total.iter_mut().enumerate() {
            let mut sum = costs[ordinal].instructions;
            for (callee, factor) in &costs[ordinal].calls {
                let called = previous.get(*callee as usize).copied().unwrap_or(0);
                sum = sum.saturating_add(called.saturating_mul(*factor));
            }
            *weight = sum;
        }
    }
    for function in functions.iter_mut() {
        for block in &mut function.blocks {
            for instruction in &mut block.instructions {
                if let IrInstruction::Define {
                    operation: IrOperation::LoopSplit { chunk, weight, .. },
                    ..
                } = instruction
                {
                    // The chunk's own loop is charged [`LOOP_FACTOR`] like any
                    // other, so dividing it out turns the function's total back
                    // into what one iteration costs — which is the unit the
                    // runtime allowance multiplies the span by. A loop nested
                    // inside the body keeps its own factor, which is the whole
                    // point: its trip count is unknown and it does more work.
                    let chunk_weight = total.get(*chunk as usize).copied().unwrap_or(0);
                    *weight = (chunk_weight / LOOP_FACTOR).max(1);
                }
            }
        }
    }
    super::work::assign(functions, &total);
    total
}

/// How much an instruction inside a loop is charged over one outside it.
///
/// A static count cannot know a trip count, and the whole point of the weight
/// is to tell a body that does real work from one that does two operations. A
/// fixed multiplier per nesting level is the smallest rule that does that; it
/// is an estimate and is stated as one.
pub(super) const LOOP_FACTOR: u64 = 16;

/// What one function costs before its callees are substituted in.
struct Cost {
    /// Its own instructions, each charged for the loops it sits in.
    instructions: u64,
    /// Every function it calls, with the charge its *call site* carries. A call
    /// inside a loop runs once per iteration, so the callee's whole cost is
    /// charged at that site's depth — which is the difference between reading a
    /// compute-heavy body as heavy and reading it as three instructions.
    calls: Vec<(u32, u64)>,
}

fn cost(function: &IrFunction) -> Cost {
    let depths = loop_depths(function.blocks());
    let mut instructions = 0_u64;
    let mut calls = Vec::new();
    for (index, block) in function.blocks().iter().enumerate() {
        let factor = LOOP_FACTOR.saturating_pow(u32::from(depths[index]).min(4));
        let count = u64::try_from(block.instructions().len()).unwrap_or(u64::MAX);
        instructions = instructions.saturating_add(count.saturating_mul(factor));
        for instruction in block.instructions() {
            let IrInstruction::Define { operation, .. } = instruction else {
                continue;
            };
            match operation {
                IrOperation::Call { function, .. } => calls.push((*function, factor)),
                // A split reaches its chunk in either world, and the splitter's
                // own descent is bounded by the allowance rather than by the
                // range, so the site is charged the chunk it will run.
                IrOperation::LoopSplit { chunk, .. } => calls.push((*chunk, factor)),
                _ => {}
            }
        }
    }
    Cost {
        instructions,
        calls,
    }
}

/// How many loops each block sits inside.
///
/// A back edge is a jump to a block that dominates the jumping block, and this
/// tests exactly that rather than approximating it: delete the target and ask
/// whether the jumping block is still reachable from the entry. Block order
/// alone can mistake jumps to exit blocks for back edges and greatly
/// overestimate the cost of a loop body.
///
/// The loop's own extent is then approximated by the block interval, which
/// over-counts an exit block or two on a counted range. That is an estimate
/// inside an estimate and is stated as one; the back-edge test is not, because
/// getting it wrong is a factor of thousands rather than of a few instructions.
pub(super) fn loop_depths(blocks: &[IrBlock]) -> Vec<u8> {
    let mut depths = vec![0_u8; blocks.len()];
    for (index, block) in blocks.iter().enumerate() {
        let IrTerminator::Jump { target, .. } = block.terminator() else {
            continue;
        };
        if target.index() > index || reachable_without(blocks, target.index(), index) {
            continue;
        }
        for depth in &mut depths[target.index()..=index] {
            *depth = depth.saturating_add(1);
        }
    }
    depths
}

/// Whether `goal` is reachable from the entry block without passing through
/// `removed`.
fn reachable_without(blocks: &[IrBlock], removed: usize, goal: usize) -> bool {
    if removed == 0 || goal == removed {
        return false;
    }
    let mut seen = vec![false; blocks.len()];
    let mut pending = vec![0_usize];
    seen[0] = true;
    while let Some(index) = pending.pop() {
        if index == goal {
            return true;
        }
        let Some(block) = blocks.get(index) else {
            continue;
        };
        let successors: Vec<usize> = match block.terminator() {
            IrTerminator::Jump { target, .. } => vec![target.index()],
            IrTerminator::Match { targets, .. } => targets
                .iter()
                .map(|target| target.block().index())
                .collect(),
            IrTerminator::IntegerMatch {
                targets, default, ..
            } => targets
                .iter()
                .map(|target| target.block().index())
                .chain(default.iter().map(|target| target.index()))
                .collect(),
            IrTerminator::Return { .. } | IrTerminator::Unreachable => Vec::new(),
        };
        for successor in successors {
            if successor != removed
                && let Some(visited) = seen.get_mut(successor)
                && !*visited
            {
                *visited = true;
                pending.push(successor);
            }
        }
    }
    false
}

/// The shared synthesis cell one lowering threads through every rewrite and
/// helper builder.
pub(crate) type SynthesisCell = RefCell<Synthesis>;

#[cfg(test)]
mod tests {
    use super::{LoopCombine, U64, identity, keep_captures, operation, used_captures};
    use crate::lowering::{IrBlockId, IrValueId};
    use crate::{
        IrAddressed, IrBlock, IrBooleanOperation, IrConstant, IrDrop, IrDropSubject, IrEnumType,
        IrFunction, IrInstruction, IrIntegerOperation, IrMatchTarget, IrOperation, IrSynthesis,
        IrTerminator, IrType,
    };

    #[test]
    fn capture_need_crosses_phi_cycles_for_calls_drops_returns_and_reconstruction() {
        let referent = IrAddressed::Integer {
            width: 64,
            signed: false,
        };
        let address = IrType::Address(referent);
        let value = IrValueId;
        let mut types = vec![U64; 20];
        for index in [3, 6, 9, 10, 11, 14, 15, 16] {
            types[index] = address;
        }
        types[19] = IrType::Bool;
        let parameters = |indices: std::ops::Range<u32>| {
            indices
                .map(|index| (value(index), types[index as usize]))
                .collect()
        };
        let mut function = IrFunction {
            phase: crate::IrPhase::Run,
            analysis: crate::IrAnalysisTables::default(),
            name: "capture_need".into(),
            parameters: parameters(0..9),
            readonly_reference_parameters: vec![value(3), value(6)],
            whole_read_reference_parameters: Vec::new(),
            whole_write_reference_parameters: Vec::new(),
            box_keeping_reference_parameters: Vec::new(),
            unnamed_reference_parameters: Vec::new(),
            source_signature: None,
            source_calls: Vec::new(),
            lock_ledger: Vec::new(),
            result: U64,
            values: types.clone(),
            counted_ranges: Vec::new(),
            overlaps: Vec::new(),
            sequential_calls: Vec::new(),
            synthesis: Some(IrSynthesis::Chunk),
            waits: false,
            blocks: vec![
                IrBlock {
                    sources: Vec::new(),
                    origins: Vec::new(),
                    parameter_roles: Vec::new(),
                    parameters: Vec::new(),
                    instructions: vec![
                        IrInstruction::Define {
                            result: value(9),
                            ty: address,
                            operation: IrOperation::AddressOf {
                                value: value(7),
                                referent,
                            },
                        },
                        IrInstruction::Define {
                            result: value(10),
                            ty: address,
                            operation: IrOperation::AddressOf {
                                value: value(8),
                                referent,
                            },
                        },
                    ],
                    terminator: IrTerminator::Jump {
                        target: IrBlockId(1),
                        arguments: [3, 4, 5, 6, 9, 10].map(value).to_vec(),
                        drops: Vec::new(),
                    },
                },
                IrBlock {
                    sources: Vec::new(),
                    origins: Vec::new(),
                    parameter_roles: Vec::new(),
                    parameters: parameters(11..17),
                    instructions: vec![
                        IrInstruction::Define {
                            result: value(17),
                            ty: U64,
                            operation: IrOperation::Call {
                                function: 0,
                                arguments: vec![value(11)],
                            },
                        },
                        IrInstruction::Define {
                            result: value(18),
                            ty: U64,
                            operation: IrOperation::Load {
                                address: value(15),
                                referent,
                            },
                        },
                        IrInstruction::Define {
                            result: value(19),
                            ty: IrType::Bool,
                            operation: IrOperation::Constant(IrConstant::Bool(true)),
                        },
                    ],
                    terminator: IrTerminator::Match {
                        scrutinee: value(19),
                        enum_type: IrEnumType::Bool,
                        targets: vec![
                            IrMatchTarget {
                                tag: 1,
                                block: IrBlockId(2),
                            },
                            IrMatchTarget {
                                tag: 0,
                                block: IrBlockId(3),
                            },
                        ],
                    },
                },
                IrBlock {
                    sources: Vec::new(),
                    origins: Vec::new(),
                    parameter_roles: Vec::new(),
                    parameters: Vec::new(),
                    instructions: Vec::new(),
                    terminator: IrTerminator::Jump {
                        target: IrBlockId(1),
                        arguments: (11..17).map(value).collect(),
                        drops: vec![IrDrop {
                            subject: IrDropSubject::Value(value(12)),
                            ty: U64,
                        }],
                    },
                },
                IrBlock {
                    sources: Vec::new(),
                    origins: Vec::new(),
                    parameter_roles: Vec::new(),
                    parameters: Vec::new(),
                    instructions: Vec::new(),
                    terminator: IrTerminator::Return {
                        value: value(13),
                        drops: Vec::new(),
                    },
                },
            ],
        };
        let needed = used_captures(&mut function, 2, &[]).expect("valid chunk graph");
        assert_eq!(
            function.parameters.len(),
            9,
            "the interface stays until captures are dropped"
        );
        keep_captures(&mut function, &needed).expect("one mark for each capture");
        assert_eq!(needed, [true, true, true, false, true, false]);
        assert_eq!(function.readonly_reference_parameters, [value(3)]);
        assert_eq!(
            function
                .parameters
                .iter()
                .map(|(value, _)| value.0)
                .collect::<Vec<_>>(),
            [0, 1, 2, 3, 4, 5, 7]
        );
        assert_eq!(
            function.blocks[0].instructions.len(),
            1,
            "only unused reconstruction disappears"
        );
        assert_eq!(
            function.blocks[1].instructions.len(),
            3,
            "unused call/load results do not erase runtime uses"
        );
        assert_eq!(
            function.blocks[1]
                .parameters
                .iter()
                .map(|(value, _)| value.0)
                .collect::<Vec<_>>(),
            [11, 12, 13, 15]
        );
        for block in &function.blocks {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &block.terminator
            {
                assert_eq!(
                    arguments.len(),
                    function.blocks[target.index()].parameters.len()
                );
            }
        }
    }

    /// Every admitted combine, so a widening of the set has to come through
    /// here and answer the property below for its new entry.
    const ADMITTED: [LoopCombine; 11] = [
        LoopCombine::AddWrap,
        LoopCombine::AddSaturating,
        LoopCombine::MultiplyWrap,
        LoopCombine::BitAnd,
        LoopCombine::BitOr,
        LoopCombine::BitXor,
        LoopCombine::Minimum,
        LoopCombine::Maximum,
        LoopCombine::And,
        LoopCombine::Or,
        LoopCombine::ExclusiveOr,
    ];

    /// The identity element of every admitted combine is two-sided, at every
    /// width the combine can carry.
    ///
    /// This is the property the whole split rests on and the one nothing else
    /// checks. A chunk of an empty subrange returns the accumulator it was
    /// seeded with, and the right half of every split is seeded with this
    /// value; if it were not an identity, a program's answer would depend on
    /// how many chunks the runtime cut, which is exactly the observable the
    /// design promises does not exist. It is a property of a table rather than
    /// of a program, so a table test is what states it — and it is deliberately
    /// evaluated here rather than through the emitted code, so the check does
    /// not share a defect with the thing it checks.
    #[test]
    fn the_identity_of_every_admitted_combine_is_two_sided() {
        for combine in ADMITTED {
            let mut carried = 0;
            for width in [8_u8, 16, 32, 64] {
                for signed in [false, true] {
                    let ty = IrType::Integer { width, signed };
                    let Some(IrConstant::Integer { bits: unit, .. }) = identity(combine, ty) else {
                        continue;
                    };
                    carried += 1;
                    let Ok(operation) = operation(combine) else {
                        panic!("{combine:?} has an integer identity but is not an integer combine");
                    };
                    for sample in samples(width) {
                        assert_eq!(
                            apply(operation, unit, sample, width, signed),
                            mask(sample, width),
                            "{combine:?} at {}{width}: {unit} is not a left identity",
                            if signed { "i" } else { "u" }
                        );
                        assert_eq!(
                            apply(operation, sample, unit, width, signed),
                            mask(sample, width),
                            "{combine:?} at {}{width}: {unit} is not a right identity",
                            if signed { "i" } else { "u" }
                        );
                    }
                }
            }
            if let Some(IrConstant::Bool(unit)) = identity(combine, IrType::Bool) {
                carried += 1;
                let Err(operation) = operation(combine) else {
                    panic!("{combine:?} has a Bool identity but is not a boolean combine");
                };
                for sample in [false, true] {
                    assert_eq!(apply_boolean(operation, unit, sample), sample);
                    assert_eq!(apply_boolean(operation, sample, unit), sample);
                }
            }
            assert!(
                carried > 0,
                "{combine:?} is admitted and has an identity at no type at all"
            );
        }
    }

    /// Operand values that separate the entries: the extremes each ordering
    /// identity has to survive, and a value with mixed bits.
    fn samples(width: u8) -> Vec<u64> {
        let all_ones = mask(u64::MAX, width);
        vec![
            0,
            1,
            2,
            all_ones,
            all_ones >> 1,
            (all_ones >> 1) + 1,
            mask(0x0F0F_0F0F_0F0F_0F0F, width),
        ]
    }

    fn mask(bits: u64, width: u8) -> u64 {
        if width == 64 {
            bits
        } else {
            bits & ((1_u64 << width) - 1)
        }
    }

    /// One application of an admitted integer combine, at one width, evaluated
    /// independently of anything the compiler emits.
    fn apply(operation: IrIntegerOperation, left: u64, right: u64, width: u8, signed: bool) -> u64 {
        let (left, right) = (mask(left, width), mask(right, width));
        let ordered = |take_smaller: bool| {
            let take_left = if signed {
                (signed_value(left, width) < signed_value(right, width)) == take_smaller
            } else {
                (left < right) == take_smaller
            };
            if take_left { left } else { right }
        };
        mask(
            match operation {
                IrIntegerOperation::AddWrap => left.wrapping_add(right),
                IrIntegerOperation::AddSaturating => {
                    assert!(!signed);
                    (u128::from(left) + u128::from(right)).min(u128::from(mask(u64::MAX, width)))
                        as u64
                }
                IrIntegerOperation::MultiplyWrap => left.wrapping_mul(right),
                IrIntegerOperation::BitAnd => left & right,
                IrIntegerOperation::BitOr => left | right,
                IrIntegerOperation::BitXor => left ^ right,
                IrIntegerOperation::Minimum => ordered(true),
                IrIntegerOperation::Maximum => ordered(false),
                other => panic!("{other:?} is not an admitted combine"),
            },
            width,
        )
    }

    fn signed_value(bits: u64, width: u8) -> i128 {
        let bits = mask(bits, width);
        if bits & (1_u64 << (width - 1)) == 0 {
            i128::from(bits)
        } else {
            i128::from(bits) - (1_i128 << width)
        }
    }

    fn apply_boolean(operation: IrBooleanOperation, left: bool, right: bool) -> bool {
        match operation {
            IrBooleanOperation::And => left && right,
            IrBooleanOperation::Or => left || right,
            IrBooleanOperation::ExclusiveOr => left != right,
            IrBooleanOperation::Not => panic!("a unary operation is not a combine"),
        }
    }
}
