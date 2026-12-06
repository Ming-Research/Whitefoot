//! A loop whose header ends in a `match` over a nominal enum, emitted as one
//! function per arm (compiler/match-dispatch-lowering).
//!
//! The header becomes an always-inline dispatch function that computes the
//! header's values and transfers through a handler table indexed by the
//! tag, or a threaded enum's trailing handler word, to the selected arm;
//! every edge back to the header
//! becomes a guaranteed tail call of the dispatch function, so each arm ends
//! in its own indirect transfer. All parts take one parameter list — the
//! header's parameters, the header values the arms read, the values from
//! before the loop that it reads, and the function's frame — because a
//! guaranteed tail call needs identical prototypes. The frame stays in the
//! enclosing function's activation, which calls the dispatch function once
//! and returns its result.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;

use super::{
    BackendFailure, FunctionEmitter, FunctionFramePlan, FunctionSlot, RESULT_POINTER, block_label,
    llvm_type_with_references, value_name,
};
use crate::backend::emission::{FunctionBody, Linkage, Module, Parameter, References, Signature};
use crate::{
    IrBlock, IrBlockId, IrDrop, IrEnumType, IrFunction, IrInstruction, IrTerminator, IrType,
    IrValueId,
};

/// Reachability shared by the program-wide census and function emission.
pub(super) fn reachable(function: &IrFunction) -> Result<Vec<bool>, BackendFailure> {
    let mut seen = vec![false; function.blocks().len()];
    let mut pending = if seen.is_empty() { Vec::new() } else { vec![0] };
    while let Some(index) = pending.pop() {
        let visited = seen.get_mut(index).ok_or(BackendFailure::InvalidIr)?;
        if !*visited {
            *visited = true;
            pending.extend(successors(&function.blocks()[index]));
        }
    }
    Ok(seen)
}

/// The ABI every part shares: its calling convention, its argument
/// registers on the target and the function attribute written on every part's
/// definition and on every call into or between the parts, and on the entry
/// function's one call into the chain.
#[derive(Clone, Copy)]
pub(crate) struct PartAbi {
    pub(crate) convention: &'static str,
    registers: ArgumentRegisters,
    pub(crate) attribute: &'static str,
}

/// The calling convention of every part, with its argument registers on the
/// target: the convention without callee-saved registers where the host's
/// assembler accepts it at run time, so the values the parts pass stay in
/// registers across the chain, and the C convention otherwise. The register counts
/// are those measured for each convention and target with the parts' own
/// transfer, a guaranteed tail call through a table-loaded address
/// (compiler/match-dispatch-lowering): on x86-64 outside Windows that
/// address takes one of the twelve registers `preserve_none` passes
/// arguments in. A loop whose parts would need more is not split.
///
/// On x86-64 that convention still keeps RBP callee-saved, so a part that
/// uses it as a scratch register would save and restore it on every
/// transfer. Where the host's x86-64 backend is probed to honor
/// `"no_callee_saved_registers"` on definitions and calls alike, the
/// attribute removes that preservation from the chain. A call under the
/// attribute tells its caller that RBP is clobbered, so its caller saves it
/// around the call: the enclosing function does not make that call, and the
/// entry function (`emit_dispatch_entry`), which has the parts' convention
/// without the attribute, does and is the one place that saves RBP.
/// Definitions and calls both carry it: a callee that saves nothing under a
/// call that still counts on RBP surviving would be wrong code.
/// Every other target and host gets no attribute.
pub(crate) fn convention_for(facts: &crate::toolchain::ToolchainFacts, triple: &str) -> PartAbi {
    let aarch64 = triple.starts_with("aarch64");
    let windows = triple.contains("windows");
    if facts.preserve_none {
        let integer = if aarch64 {
            24
        } else if windows {
            12
        } else {
            11
        };
        PartAbi {
            convention: "preserve_nonecc ",
            registers: ArgumentRegisters::Separate { integer, float: 8 },
            attribute: if triple.starts_with("x86_64") && facts.no_callee_saved_registers {
                " \"no_callee_saved_registers\""
            } else {
                ""
            },
        }
    } else if windows {
        PartAbi {
            convention: "",
            registers: ArgumentRegisters::Shared(4),
            attribute: "",
        }
    } else {
        let integer = if aarch64 { 8 } else { 6 };
        PartAbi {
            convention: "",
            registers: ArgumentRegisters::Separate { integer, float: 8 },
            attribute: "",
        }
    }
}

fn convention(triple: &str) -> PartAbi {
    convention_for(crate::toolchain::facts(), triple)
}

/// How many arguments a convention passes in registers.
#[derive(Clone, Copy)]
enum ArgumentRegisters {
    /// Separate integer and floating-point register sequences.
    Separate { integer: usize, float: usize },
    /// One sequence of positions shared by both kinds (Windows x64).
    Shared(usize),
}

impl ArgumentRegisters {
    /// The integer and floating-point argument registers parameters of these
    /// LLVM types take, or the first type that is not a pointer, an integer,
    /// a float or a range's `{ ptr, i64 }` pair.
    fn demand(types: &[String]) -> Result<(usize, usize), String> {
        let (mut integer, mut float) = (0_usize, 0_usize);
        for ty in types {
            match ty.as_str() {
                "ptr" => integer += 1,
                "float" | "double" => float += 1,
                "{ ptr, i64 }" => integer += 2,
                other
                    if other.strip_prefix('i').is_some_and(|width| {
                        !width.is_empty() && width.bytes().all(|byte| byte.is_ascii_digit())
                    }) =>
                {
                    integer += 1;
                }
                other => return Err(other.to_owned()),
            }
        }
        Ok((integer, float))
    }

    fn fits(self, (integer, float): (usize, usize)) -> bool {
        match self {
            Self::Separate {
                integer: integers,
                float: floats,
            } => integer <= integers && float <= floats,
            Self::Shared(positions) => integer + float <= positions,
        }
    }

    fn describe(self) -> String {
        match self {
            Self::Separate { integer, float } => format!("{integer} integer and {float} floating"),
            Self::Shared(positions) => format!("{positions} shared"),
        }
    }
}

/// One recognised dispatch loop of a function.
pub(super) struct DispatchLoop {
    pub(super) header: IrBlockId,
    /// The enum the header's `match` takes apart.
    pub(super) matched: crate::IrNominalId,
    /// The loop's blocks other than the header.
    pub(super) region: Vec<bool>,
    /// One arm per distinct match target, in the order of the header's
    /// targets, with the blocks its function contains.
    pub(super) arms: Vec<(IrBlockId, Vec<bool>)>,
    /// The handler table: for every tag, the index of its arm.
    pub(super) table: Vec<usize>,
    /// Values the header defines and the arms read.
    pub(super) header_values: Vec<IrValueId>,
    /// Values defined before the loop and read inside it.
    pub(super) invariants: Vec<IrValueId>,
}

fn successors(block: &IrBlock) -> Vec<usize> {
    match block.terminator() {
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
    }
}

/// Conservative storage boundaries, before target-dependent split selection.
/// A possible split's header is excluded because its instructions may be
/// hoisted into the enclosing activation. Arm and enclosing blocks each keep
/// their own identity even when a target ultimately emits the function whole.
pub(in crate::backend) fn storage_parts(
    function: &IrFunction,
) -> Result<Vec<Option<usize>>, BackendFailure> {
    let (plan, _) = find(function, &reachable(function)?);
    let mut parts = vec![Some(0); function.blocks().len()];
    if let Some(plan) = plan {
        parts[plan.header.index()] = None;
        for (part, (_, blocks)) in plan.arms.iter().enumerate() {
            for (block, member) in blocks.iter().enumerate() {
                if *member {
                    parts[block] = Some(part + 1);
                }
            }
        }
    }
    Ok(parts)
}

/// The blocks reachable from `starts` without entering `header`.
fn reach(function: &IrFunction, starts: &[usize], header: usize) -> Vec<bool> {
    let mut seen = vec![false; function.blocks().len()];
    let mut pending = starts.to_vec();
    while let Some(index) = pending.pop() {
        if index == header || seen[index] {
            continue;
        }
        seen[index] = true;
        pending.extend(successors(&function.blocks()[index]));
    }
    seen
}

fn defined_values(block: &IrBlock, into: &mut HashSet<IrValueId>) {
    into.extend(block.parameters().iter().map(|(value, _)| *value));
    for instruction in block.instructions() {
        if let IrInstruction::Define { result, .. } = instruction {
            into.insert(*result);
        }
    }
}

fn used_values(block: &IrBlock, into: &mut BTreeSet<IrValueId>) {
    for instruction in block.instructions() {
        into.extend(instruction.operands());
    }
    into.extend(block.terminator().operands());
}

/// Why a loop around a `match` is not a dispatch loop, or why a dispatch loop
/// is not split, for the dispatch ledger (compiler/match-dispatch-lowering).
pub(super) struct Rejection {
    /// The enum the loop's `match` takes apart.
    pub(super) matched: crate::IrNominalId,
    pub(super) reason: String,
}

/// The loops of a function whose `match` over a nominal enum with at least
/// two targets lies on a cycle through it: the first, in block order, that
/// heads a dispatch loop, and every other with the first condition it fails.
/// A `match` inside the loop of a `match` considered before it, such as one
/// in an arm, is not a loop of its own.
/// A dispatch loop's header ends in that `match`, none of whose targets
/// takes parameters; the blocks reachable from its targets without passing
/// through it are entered only from it and leave only by returning or by
/// jumping back to it.
pub(super) fn find(
    function: &IrFunction,
    reachable: &[bool],
) -> (Option<DispatchLoop>, Vec<Rejection>) {
    let blocks = function.blocks();
    let mut found = None;
    let mut rejections = Vec::new();
    let mut covered = vec![false; blocks.len()];
    for (header, block) in blocks.iter().enumerate() {
        if header == 0 || !reachable[header] {
            continue;
        }
        let IrTerminator::Match {
            enum_type: IrEnumType::Nominal(matched),
            targets,
            ..
        } = block.terminator()
        else {
            continue;
        };
        if targets.len() < 2 {
            continue;
        }
        let starts: Vec<usize> = targets
            .iter()
            .map(|target| target.block().index())
            .collect();
        let region = reach(function, &starts, header);
        let cyclic = blocks
            .iter()
            .enumerate()
            .any(|(index, member)| region[index] && successors(member).contains(&header));
        if !cyclic || covered[header] {
            continue;
        }
        for (index, member) in region.iter().enumerate() {
            covered[index] |= *member;
        }
        let reject = |reason: String| Rejection {
            matched: *matched,
            reason,
        };
        if found.is_some() {
            rejections.push(reject(
                "only the function's first dispatch loop is split".to_owned(),
            ));
            continue;
        }
        if targets
            .iter()
            .any(|target| !blocks[target.block().index()].parameters().is_empty())
        {
            rejections.push(reject("a target of its match takes parameters".to_owned()));
            continue;
        }
        if region[0] {
            rejections.push(reject("the loop contains the function's entry".to_owned()));
            continue;
        }
        let mut problem = None;
        for (index, candidate) in blocks.iter().enumerate() {
            if !reachable[index] || problem.is_some() {
                continue;
            }
            for successor in successors(candidate) {
                if region[index] && successor == header {
                    // Source `continue` and body fallthrough both lower to
                    // this parameterized jump, with cleanup on the edge.
                    // Their source spelling cannot affect split eligibility.
                    if !matches!(candidate.terminator(), IrTerminator::Jump { .. }) {
                        problem = Some("an edge back to its match is not a jump".to_owned());
                    }
                } else if region[index] && !region[successor] {
                    // The arm whose blocks reach this exit.
                    let arm = targets
                        .iter()
                        .find(|target| reach(function, &[target.block().index()], header)[index])
                        .map_or(0, |target| target.tag());
                    problem = Some(format!(
                        "the arm for tag {arm} leaves the loop other than by returning"
                    ));
                } else if !region[index] && index != header && region[successor] {
                    problem = Some(
                        "the loop is entered other than at its match, which is therefore not its header"
                            .to_owned(),
                    );
                }
                if problem.is_some() {
                    break;
                }
            }
        }
        if let Some(problem) = problem {
            rejections.push(reject(problem));
            continue;
        }
        let mut arms: Vec<(IrBlockId, Vec<bool>)> = Vec::new();
        let max_tag = targets.iter().map(|target| target.tag()).max().unwrap_or(0);
        let mut table = vec![usize::MAX; max_tag as usize + 1];
        for target in targets {
            let arm = match arms.iter().position(|(block, _)| *block == target.block()) {
                Some(arm) => arm,
                None => {
                    let blocks = reach(function, &[target.block().index()], header);
                    arms.push((target.block(), blocks));
                    arms.len() - 1
                }
            };
            table[target.tag() as usize] = arm;
        }
        if table.contains(&usize::MAX) {
            rejections.push(reject("its match leaves a tag without a target".to_owned()));
            continue;
        }
        let mut loop_defined = HashSet::new();
        let mut header_defined = HashSet::new();
        defined_values(block, &mut header_defined);
        loop_defined.extend(header_defined.iter().copied());
        let mut loop_used = BTreeSet::new();
        let mut region_used = BTreeSet::new();
        used_values(block, &mut loop_used);
        for (index, member) in blocks.iter().enumerate() {
            if region[index] {
                defined_values(member, &mut loop_defined);
                used_values(member, &mut region_used);
            }
        }
        loop_used.extend(region_used.iter().copied());
        let header_parameters: HashSet<IrValueId> =
            block.parameters().iter().map(|(value, _)| *value).collect();
        let header_values = region_used
            .iter()
            .copied()
            .filter(|value| header_defined.contains(value) && !header_parameters.contains(value))
            .collect();
        let invariants = loop_used
            .iter()
            .copied()
            .filter(|value| !loop_defined.contains(value))
            .collect();
        let Some(header) = IrBlockId::from_index(header) else {
            continue;
        };
        found = Some(DispatchLoop {
            header,
            matched: *matched,
            region,
            arms,
            table,
            header_values,
            invariants,
        });
    }
    (found, rejections)
}

/// What [`FunctionEmitter::loop_invariants`] finds the loop cannot change.
#[derive(Default)]
struct LoopInvariants {
    /// Header instructions, by index, the enclosing function computes once.
    hoisted: Vec<usize>,
    hoisted_values: HashSet<IrValueId>,
    /// Hoisted candidates for the parts, before cursor selection removes
    /// reads that only the enclosing function needs.
    passed: Vec<IrValueId>,
    /// Header parameters passed through unchanged that nothing in the loop
    /// reads once the hoisted work has left it.
    dropped: HashSet<IrValueId>,
    facts: HashMap<IrValueId, String>,
    /// For a reference whose box the loop never replaces, every projection
    /// of its referent inside the loop, mapped to the one the enclosing
    /// function computes: (the header parameter, the block and index of that
    /// projection's instruction).
    pinned: Vec<(IrValueId, usize, usize)>,
    replaced: HashMap<IrValueId, IrValueId>,
    /// For a reference whose box the loop keeps and which the loop hands to
    /// callees that cannot replace that box: the reference and its hoisted
    /// projection, which each part stores in a slot of its own.
    pins: Vec<(IrValueId, IrValueId)>,
    /// The call arguments that name such a reference, which each part
    /// replaces by its slot.
    pin_arguments: HashMap<IrValueId, IrValueId>,
    /// References whose every projection is hoisted, which the loop then
    /// only hands on to itself through joins and its own back-edge place.
    unread: HashSet<IrValueId>,
    /// Header parameters every back edge passes through unchanged.
    passed_through: HashSet<IrValueId>,
}

impl LoopInvariants {
    /// Records that the parts hand `arguments`, each naming `parameter`, to
    /// callees through a slot holding `canonical`, the box's hoisted
    /// projection; a pinned reference the loop hands to no callee needs none.
    fn pin(&mut self, parameter: IrValueId, canonical: IrValueId, arguments: &[IrValueId]) {
        if arguments.is_empty() {
            return;
        }
        self.pins.push((parameter, canonical));
        for argument in arguments {
            self.pin_arguments.insert(*argument, parameter);
        }
        if !self.passed.contains(&canonical) {
            self.passed.push(canonical);
        }
    }
}

/// Which part of a split function is being emitted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Part {
    /// The enclosing function: everything before the loop.
    Enclosing,
    /// The dispatch function: the header and its table transfer.
    Header,
    /// One arm's function.
    Arm,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Role {
    /// A header parameter.
    Carried,
    /// A value the header defines and the arms read.
    HeaderValue,
    /// A value from before the loop.
    Invariant,
    /// A header value the enclosing function computes once, because the
    /// loop cannot change it.
    Hoisted,
    /// The matched element's address, which every edge into the header
    /// passes for the index it gives the header (see [`Cursor`]).
    Cursor,
}

/// The header's `match` reads the element a header parameter indexes in a
/// run of slots at an address the loop cannot change, and the arms read
/// that element through its address. The parts then carry the address as
/// well as the index: an edge into the header passes the address of the
/// element its index selects. A known constant step moves the received
/// address; a mixed join carries the addresses formed on its qualified
/// predecessors, while any other index forms an address from the run.
/// The header uses the address it receives instead of forming it from the
/// index.
#[derive(Clone)]
struct Cursor {
    /// The header value addressing the matched element.
    place: IrValueId,
    /// The header parameter that indexes it.
    index: IrValueId,
    /// Values that are `index` plus a small constant number of elements.
    steps: HashMap<IrValueId, u64>,
    /// The arm's joins that carry the address through a pointer join.
    joins: Vec<CursorJoin>,
    /// The run's address.
    run: IrValueId,
    /// The header instruction that defines `place`.
    instruction: usize,
    /// The element's type.
    element: IrType,
    /// The header projection's target-domain obligation.
    target_domain: crate::IrTargetDomainObligation,
}

/// A mixed scalar join with its existing bounds test distributed over
/// incoming edges. Only qualified edges enter the join, so its address phi
/// never requires a speculative address from an unbounded target.
#[derive(Clone)]
struct CursorJoin {
    block: IrBlockId,
    guard: JoinGuard,
    /// The blocks of the guard's failure path.
    failure_blocks: Vec<bool>,
    /// The source each join parameter the failure path reads stands for.
    failure_aliases: HashMap<IrValueId, IrValueId>,
}

/// A join block's only work: a test of its parameter `index` below `bound`
/// whose result `test` its Bool `match` branches on.
#[derive(Clone)]
struct JoinGuard {
    test: IrValueId,
    index: IrValueId,
    /// The position of `index` among the join's parameters.
    position: usize,
    bound: IrValueId,
    success: IrBlockId,
    failure: IrBlockId,
}

/// The guard of a block that only tests one of its own parameters below a
/// bound, u64 `index < bound` or `bound > index`, and branches on the
/// result: a pure comparison each incoming edge can repeat with its own
/// argument, leaving exactly the hypotheses the join established.
fn guard_shape(block: &IrBlock) -> Option<JoinGuard> {
    let [
        IrInstruction::Define {
            result,
            ty: IrType::Bool,
            operation:
                crate::IrOperation::Integer {
                    operation,
                    operand_type:
                        IrType::Integer {
                            width: 64,
                            signed: false,
                        },
                    arguments,
                },
        },
    ] = block.instructions()
    else {
        return None;
    };
    let (index, bound) = match (operation, arguments.as_slice()) {
        (crate::IrIntegerOperation::Less, [index, bound])
        | (crate::IrIntegerOperation::Greater, [bound, index]) => (*index, *bound),
        _ => return None,
    };
    let position = block
        .parameters()
        .iter()
        .position(|(value, _)| *value == index)?;
    let IrTerminator::Match {
        scrutinee,
        enum_type: IrEnumType::Bool,
        targets,
    } = block.terminator()
    else {
        return None;
    };
    if scrutinee != result || targets.len() != 2 {
        return None;
    }
    let target = |tag: u32| {
        targets
            .iter()
            .find(|target| target.tag() == tag)
            .map(|target| target.block())
    };
    Some(JoinGuard {
        test: *result,
        index,
        position,
        bound,
        success: target(1)?,
        failure: target(0)?,
    })
}

fn joined_cursor_name(value: IrValueId) -> String {
    format!("%wf.cursor.v{}", value.ordinal())
}

fn predecessor_cursor_name(value: IrValueId, predecessor: IrBlockId) -> String {
    format!(
        "%wf.cursor.v{}.from.b{}",
        value.ordinal(),
        predecessor.index()
    )
}

/// The emission state of one split function.
pub(super) struct DispatchEmission {
    pub(super) plan: DispatchLoop,
    pub(super) part: Part,
    symbol: String,
    /// The function the enclosing function calls to reach the chain where
    /// the parts carry [`PartAbi::attribute`] (see `emit_dispatch_entry`).
    enter_symbol: String,
    arm_symbols: Vec<String>,
    table_symbol: String,
    parameters: Vec<(IrValueId, IrType, Role)>,
    /// The header instructions, by index, that the enclosing function
    /// computes once before calling the dispatch function.
    hoisted: Vec<usize>,
    /// The checked reference facts of a parameter that holds the same
    /// pointer as one of the function's own parameters.
    facts: HashMap<IrValueId, String>,
    /// Box-referent projections of references whose box the loop keeps,
    /// computed once by the enclosing function (see [`LoopInvariants`]).
    pinned: Vec<(IrValueId, usize, usize)>,
    replaced: HashMap<IrValueId, IrValueId>,
    /// See [`LoopInvariants::pins`] and [`LoopInvariants::pin_arguments`].
    pins: Vec<(IrValueId, IrValueId)>,
    pin_arguments: HashMap<IrValueId, IrValueId>,
    /// Whether the parts receive the handler table's address.
    table_base: bool,
    /// The matched element's address the parts carry, if any.
    cursor: Option<Cursor>,
    /// Values the loop cannot change that the parts read from the frame,
    /// stored there by the enclosing function before the loop.
    spilled: Vec<(IrValueId, IrType)>,
    /// Header parameters no part receives. A join inside the loop may still
    /// name one only to hand it back to itself, a value nothing reads, so
    /// each part defines it as a frozen poison value.
    dropped: Vec<(IrValueId, IrType)>,
    frame: bool,
    destination: bool,
    result: String,
    convention: &'static str,
    /// The attribute of [`PartAbi`], empty where the parts' ABI has none.
    attribute: &'static str,
    /// The enum's pointer field is the dispatch source instead of the table.
    handler_word: Option<usize>,
}

impl DispatchEmission {
    pub(super) fn handlers_by_tag(&self) -> Vec<String> {
        self.plan
            .table
            .iter()
            .map(|arm| self.arm_symbols[*arm].clone())
            .collect()
    }
}

impl FunctionFramePlan {
    /// The frame's pointers for one function of a split: the frame itself
    /// is allocated only by the enclosing function and reached by the parts
    /// through the frame pointer they receive, while a slot in `locals` is
    /// the part's own allocation. An empty frame renders nothing.
    fn render_split(
        &self,
        program: &crate::IrProgram,
        references: &mut References,
        enclosing: bool,
        locals: &HashSet<FunctionSlot>,
    ) -> Result<String, BackendFailure> {
        if self.target.is_empty() {
            return Ok(String::new());
        }
        let fields = self
            .target
            .physical_fields()
            .iter()
            .map(|field| {
                super::llvm_storage_type_with_references(program, field, &mut references.types)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let frame_type = format!("{{ {} }}", fields.join(", "));
        let align = self.target.struct_layout().align();
        let mut text = String::new();
        if enclosing {
            writeln!(text, "  %wf.frame = alloca {frame_type}, align {align}")
                .map_err(|_| BackendFailure::TextEmission)?;
        }
        for key in &self.ordered {
            let slot = self.slots.get(key).ok_or(BackendFailure::InvalidIr)?;
            let field = self
                .target
                .logical_field(slot.logical_index)
                .ok_or(BackendFailure::InvalidIr)?;
            if locals.contains(key) {
                let ty = fields
                    .get(field.physical_index() as usize)
                    .ok_or(BackendFailure::InvalidIr)?;
                writeln!(text, "  {} = alloca {ty}, align {align}", slot.pointer)
            } else {
                writeln!(
                    text,
                    "  {} = getelementptr inbounds {frame_type}, ptr %wf.frame, i32 0, i32 {}",
                    slot.pointer,
                    field.physical_index()
                )
            }
            .map_err(|_| BackendFailure::TextEmission)?;
        }
        Ok(text)
    }
}

impl FunctionEmitter<'_, '_> {
    /// Recognises this function's dispatch loop and prepares its split, or
    /// returns `None` to emit the function whole.
    pub(super) fn plan_dispatch(
        &mut self,
        reachable: &[bool],
        body_symbol: &str,
        destination: bool,
        result: &str,
    ) -> Result<Option<DispatchEmission>, BackendFailure> {
        let (found, rejections) = find(self.function, reachable);
        let over = |matched: crate::IrNominalId| {
            let name = self
                .program
                .nominal(matched)
                .map_or("an enum", |nominal| nominal.name.as_str());
            format!("{body_symbol}: not split: the loop over {name}")
        };
        let mut ledger: Vec<String> = rejections
            .iter()
            .map(|rejection| format!("{}: {}", over(rejection.matched), rejection.reason))
            .collect();
        // Integer codes have no nominal layout or dense tag-indexed table.
        // Record cyclic integer dispatches rather than silently presenting
        // them as a split candidate whose handler-word contract cannot apply.
        for (header, block) in self.function.blocks().iter().enumerate() {
            if !reachable[header] {
                continue;
            }
            let IrTerminator::IntegerMatch {
                targets, default, ..
            } = block.terminator()
            else {
                continue;
            };
            let starts: Vec<_> = targets
                .iter()
                .map(|target| target.block().index())
                .chain(default.iter().map(|target| target.index()))
                .collect();
            let region = reach(self.function, &starts, header);
            if self
                .function
                .blocks()
                .iter()
                .enumerate()
                .any(|(index, member)| region[index] && successors(member).contains(&header))
            {
                ledger.push(format!("{body_symbol}: not split: integer selection uses an ordinary switch; split handler tables require a nominal enum"));
            }
        }
        let Some(plan) = found else {
            self.dispatch_ledger.extend(ledger);
            return Ok(None);
        };
        let handler_word = self
            .dispatch_layout
            .word(plan.matched, self.function.name());
        let kind = if self.function.waits() {
            Some("the function waits")
        } else if self.grain.is_some() {
            Some("it is a recursion-budget variant")
        } else if self.sequential_clones.is_some() {
            Some("it is a sequential clone")
        } else if !self.function.overlaps().is_empty() {
            Some("the function has overlap groups")
        } else if self.function.synthesis().is_some() {
            Some("the function is compiler-synthesized")
        } else if !super::contexts::context_group_prelude(self.function).is_empty()
            || !super::shared::record_prelude(self.function).is_empty()
        {
            Some("the function has a context or shared-record prelude")
        } else {
            None
        };
        if let Some(kind) = kind {
            ledger.push(format!("{}: {kind}", over(plan.matched)));
            self.dispatch_ledger.extend(ledger);
            return Ok(None);
        }
        let header = self.block(plan.header)?.clone();
        let invariant = self.loop_invariants(&plan, &header, reachable);
        let mut parameters = Vec::new();
        for (value, ty) in header.parameters() {
            if self.storage.slot(*value).is_none() && !invariant.dropped.contains(value) {
                parameters.push((*value, *ty, Role::Carried));
            }
        }
        let header_values: Vec<IrValueId> = plan
            .header_values
            .iter()
            .copied()
            .filter(|value| !invariant.hoisted_values.contains(value))
            .collect();
        for (values, role) in [
            (&invariant.passed, Role::Hoisted),
            (&header_values, Role::HeaderValue),
            (&plan.invariants, Role::Invariant),
        ] {
            for value in values {
                // A frame address is derived again in every part.
                if self.storage.slot(*value).is_none()
                    && !self
                        .frame
                        .slots
                        .contains_key(&FunctionSlot::Address(*value))
                {
                    let ty = self.value_type(*value).ok_or(BackendFailure::InvalidIr)?;
                    parameters.push((*value, ty, role));
                }
            }
        }
        let cursor = self.element_cursor(&header, &parameters)?;
        if let Some(cursor) = &cursor {
            for (value, _, role) in &mut parameters {
                if *value == cursor.place {
                    *role = Role::Cursor;
                }
            }
        }
        let readers = self.arms_reading(&plan, &invariant, cursor.as_ref());
        // This includes the run address in each arm whose cursor edge
        // forms an address from the run rather than taking a known step.
        let mut part_reads: HashSet<IrValueId> = readers.keys().copied().collect();
        // Every part's prelude stores these values, even when that part
        // hands no pin to a callee. Keep them live without treating those
        // unconditional stores as readers for the spill order.
        part_reads.extend(invariant.pins.iter().map(|(_, canonical)| *canonical));
        parameters.retain(|(value, _, role)| match role {
            Role::Hoisted => part_reads.contains(value),
            // A reference the loop only projects, or hands to callees that
            // keep its box, reaches no part: they take its box's projection.
            Role::Invariant => part_reads.contains(value) && !invariant.unread.contains(value),
            _ => true,
        });
        let PartAbi {
            convention,
            registers,
            attribute,
        } = convention(self.target.triple());
        let mut scratch = References::default();
        let mut typed: Vec<(IrValueId, String)> = Vec::new();
        for (value, ty, _) in &parameters {
            typed.push((
                *value,
                llvm_type_with_references(self.program, *ty, &mut scratch.types)?,
            ));
        }
        let frame_before = !self.frame.target.is_empty();
        let types_without = |spilled: &HashSet<IrValueId>| {
            let mut types = Vec::new();
            if destination {
                types.push("ptr".to_owned());
            }
            types.extend(
                typed
                    .iter()
                    .filter(|(value, _)| !spilled.contains(value))
                    .map(|(_, ty)| ty.clone()),
            );
            if frame_before || !spilled.is_empty() {
                types.push("ptr".to_owned());
            }
            types
        };
        // Past the registers, the values the loop cannot change go to the
        // frame, the one the fewest arms read first; changing carried values
        // and header values never do.
        let mut spilled: HashSet<IrValueId> = HashSet::new();
        if ArgumentRegisters::demand(&types_without(&spilled))
            .is_ok_and(|demand| !registers.fits(demand))
        {
            let mut candidates: Vec<(usize, IrValueId)> = parameters
                .iter()
                .filter(|(value, _, role)| {
                    matches!(role, Role::Invariant | Role::Hoisted)
                        || (*role == Role::Carried && invariant.passed_through.contains(value))
                })
                .map(|(value, _, _)| (readers.get(value).copied().unwrap_or(0), *value))
                .collect();
            candidates.sort();
            for (_, value) in candidates {
                spilled.insert(value);
                if ArgumentRegisters::demand(&types_without(&spilled))
                    .is_ok_and(|demand| registers.fits(demand))
                {
                    break;
                }
            }
        }
        let mut types = types_without(&spilled);
        // The handler table's address travels as a parameter where a register
        // is left for it, instead of being formed again in every arm.
        let mut with_base = types.clone();
        with_base.push("ptr".to_owned());
        let table_base = handler_word.is_none()
            && spilled.is_empty()
            && ArgumentRegisters::demand(&with_base).is_ok_and(|demand| registers.fits(demand));
        if table_base {
            types = with_base;
        }
        let triple = self.target.triple();
        let name = if convention.is_empty() {
            "C"
        } else {
            "preserve_none"
        };
        let demand = match ArgumentRegisters::demand(&types) {
            Ok(demand) => demand,
            Err(ty) => {
                ledger.push(format!(
                    "{}: a part's parameter of type {ty} has no argument register class",
                    over(plan.matched)
                ));
                self.dispatch_ledger.extend(ledger);
                return Ok(None);
            }
        };
        if !registers.fits(demand) {
            ledger.push(format!(
                "{}: its parts need {} integer and {} floating argument registers, over the {} that {name} has on {triple}",
                over(plan.matched),
                demand.0,
                demand.1,
                registers.describe()
            ));
            self.dispatch_ledger.extend(ledger);
            return Ok(None);
        }
        let spills: Vec<(IrValueId, IrType)> = parameters
            .iter()
            .filter(|(value, _, _)| spilled.contains(value))
            .map(|(value, ty, _)| (*value, *ty))
            .collect();
        if !spills.is_empty() {
            self.frame = FunctionFramePlan::build(
                self.target,
                self.program,
                self.function,
                super::FunctionFrameContents {
                    storage: &self.storage,
                    result_slot: self.result_slot,
                    spills: &spills,
                },
            )?;
            parameters.retain(|(value, _, _)| !spilled.contains(value));
        }
        let matched = self
            .program
            .nominal(plan.matched)
            .map_or("an enum", |nominal| nominal.name.as_str());
        if handler_word.is_some() {
            ledger.insert(
                0,
                format!("{body_symbol}: dispatches through the handler word in each {matched}"),
            );
        }
        if cursor.is_some() {
            ledger.insert(
                0,
                format!("{body_symbol}: carries the matched {matched}'s address between the parts"),
            );
        }
        if !spills.is_empty() {
            ledger.insert(
                0,
                format!(
                    "{body_symbol}: keeps {} value{} the loop cannot change in the frame",
                    spills.len(),
                    if spills.len() == 1 { "" } else { "s" }
                ),
            );
        }
        ledger.insert(
            0,
            format!(
                "{body_symbol}: split: the loop over {matched} into {} arms, taking {} integer and {} floating of the {} argument registers that {name} has on {triple}",
                plan.arms.len(),
                demand.0,
                demand.1,
                registers.describe()
            ),
        );
        self.dispatch_ledger.extend(ledger);
        let enclosing = self.frame.render_split(
            self.program,
            &mut self.output.references,
            true,
            &HashSet::new(),
        )?;
        let frame = !enclosing.is_empty();
        self.entry_prelude = enclosing;
        self.slot_uses.borrow_mut().clear();
        let arm_symbols = (0..plan.arms.len())
            .map(|arm| format!("{body_symbol}.arm.{arm}"))
            .collect();
        Ok(Some(DispatchEmission {
            plan,
            part: Part::Enclosing,
            symbol: format!("{body_symbol}.dispatch"),
            enter_symbol: format!("{body_symbol}.enter"),
            arm_symbols,
            table_symbol: format!("{body_symbol}.dispatch.table"),
            parameters,
            hoisted: invariant.hoisted,
            facts: invariant.facts,
            pinned: invariant.pinned,
            replaced: invariant.replaced,
            pins: invariant.pins,
            pin_arguments: invariant.pin_arguments,
            spilled: spills,
            table_base,
            cursor,
            dropped: header
                .parameters()
                .iter()
                .filter(|(value, _)| invariant.dropped.contains(value))
                .copied()
                .collect(),
            frame,
            destination,
            result: result.to_owned(),
            convention,
            attribute,
            handler_word,
        }))
    }

    /// The blocks the enclosing function keeps.
    pub(super) fn enclosing_blocks(&self, reachable: &[bool]) -> Vec<bool> {
        let Some(dispatch) = &self.dispatch else {
            return reachable.to_vec();
        };
        reachable
            .iter()
            .enumerate()
            .map(|(index, &live)| {
                live && !dispatch.plan.region[index] && index != dispatch.plan.header.index()
            })
            .collect()
    }

    /// The argument list of a transfer: `carried` supplies the header
    /// parameters; header values are passed by name only into an arm.
    fn dispatch_arguments(
        &mut self,
        carried: &[(IrValueId, IrValueId)],
        into_arm: bool,
        cursor: Option<&str>,
    ) -> Result<String, BackendFailure> {
        let dispatch = self.dispatch.as_ref().ok_or(BackendFailure::InvalidIr)?;
        let parameters = dispatch.parameters.clone();
        let (destination, frame) = (dispatch.destination, dispatch.frame);
        let base = dispatch.table_base.then(|| {
            if dispatch.part == Part::Enclosing {
                format!("ptr @{}", dispatch.table_symbol)
            } else {
                "ptr %wf.dispatch.base".to_owned()
            }
        });
        if dispatch.table_base && dispatch.part == Part::Enclosing {
            let table = dispatch.table_symbol.clone();
            self.output.symbol(table);
        }
        let mut arguments = Vec::new();
        if destination {
            arguments.push(format!("ptr {RESULT_POINTER}"));
        }
        for (value, ty, role) in parameters {
            let ty_name = self.output.type_name(self.program, ty)?;
            let operand = match role {
                Role::Carried => {
                    let argument = carried
                        .iter()
                        .find(|(parameter, _)| *parameter == value)
                        .map(|(_, argument)| *argument)
                        .ok_or(BackendFailure::InvalidIr)?;
                    self.value_name(argument)
                }
                Role::Cursor if !into_arm => cursor.ok_or(BackendFailure::InvalidIr)?.to_owned(),
                Role::HeaderValue if !into_arm => "poison".to_owned(),
                Role::HeaderValue | Role::Cursor | Role::Invariant | Role::Hoisted => {
                    self.value_name(value)
                }
            };
            arguments.push(format!("{ty_name} {operand}"));
        }
        arguments.extend(base);
        if frame {
            arguments.push("ptr %wf.frame".to_owned());
        }
        Ok(arguments.join(", "))
    }

    /// Emits the transfer an edge into the dispatch header becomes: the call
    /// of the dispatch function and the return of its result from the
    /// enclosing function, or a guaranteed tail call of it from an arm.
    /// Returns whether the edge was such a transfer.
    pub(super) fn emit_dispatch_transfer(
        &mut self,
        target: IrBlockId,
        arguments: &[IrValueId],
        drops: &[IrDrop],
    ) -> Result<bool, BackendFailure> {
        let Some(dispatch) = &self.dispatch else {
            return Ok(false);
        };
        if target != dispatch.plan.header {
            return Ok(false);
        }
        let tail = dispatch.part != Part::Enclosing;
        let result = dispatch.result.clone();
        let convention = dispatch.convention;
        // A transfer between parts carries the parts' attribute. The
        // enclosing function does not call a part: where the parts have the
        // attribute it calls their entry function, which saves RBP once.
        let (symbol, attribute) = if tail {
            (dispatch.symbol.clone(), dispatch.attribute)
        } else if dispatch.attribute.is_empty() {
            (dispatch.symbol.clone(), "")
        } else {
            (dispatch.enter_symbol.clone(), "")
        };
        let cursor = dispatch.cursor.clone();
        let header = self.block(target)?;
        if header.parameters().len() != arguments.len()
            || arguments
                .iter()
                .zip(header.parameters())
                .any(|(argument, (_, ty))| self.value_type(*argument) != Some(*ty))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let carried: Vec<(IrValueId, IrValueId)> = header
            .parameters()
            .iter()
            .map(|(parameter, _)| *parameter)
            .zip(arguments.iter().copied())
            .collect();
        if !tail {
            // All hoisted header values, including those only the entering
            // cursor needs, computed once from this edge's arguments.
            let hoisted = self
                .dispatch
                .as_ref()
                .map(|dispatch| dispatch.hoisted.clone())
                .unwrap_or_default();
            let header = header.clone();
            let pinned = self
                .dispatch
                .as_ref()
                .map(|dispatch| dispatch.pinned.clone())
                .unwrap_or_default();
            // The header's parameters, and the joins inside the loop that are
            // the same values, are not defined in the enclosing function:
            // each one the hoisted work reads is named there as this edge's
            // argument for the header parameter it stands for.
            let mut read: Vec<(IrValueId, IrValueId)> = Vec::new();
            for index in &hoisted {
                if let Some(instruction) = header.instructions().get(*index) {
                    for operand in instruction.operands() {
                        read.push((operand, operand));
                    }
                }
            }
            for (parameter, block, index) in &pinned {
                let instruction = self
                    .function
                    .blocks()
                    .get(*block)
                    .and_then(|block| block.instructions().get(*index))
                    .ok_or(BackendFailure::InvalidIr)?;
                for operand in instruction.operands() {
                    read.push((operand, *parameter));
                }
            }
            let mut named: HashSet<IrValueId> = HashSet::new();
            for (value, stands_for) in read {
                let Some(position) = header
                    .parameters()
                    .iter()
                    .position(|(parameter, _)| *parameter == stands_for)
                else {
                    continue;
                };
                if !named.insert(value) || self.storage.slot(stands_for).is_some() {
                    continue;
                }
                let ty = self
                    .output
                    .type_name(self.program, header.parameters()[position].1)?;
                let argument = self.value_name(carried[position].1);
                writeln!(
                    self.output,
                    "  {} = select i1 true, {ty} {argument}, {ty} {argument}",
                    value_name(value)
                )
                .map_err(|_| BackendFailure::TextEmission)?;
            }
            for index in hoisted {
                let instruction = header
                    .instructions()
                    .get(index)
                    .ok_or(BackendFailure::InvalidIr)?;
                self.emit_instruction(target, index, instruction)?;
            }
            for (_, block, index) in pinned {
                let block_id =
                    IrBlockId::from_index(block).ok_or(BackendFailure::CounterOverflow)?;
                let instruction = self
                    .function
                    .blocks()
                    .get(block)
                    .and_then(|block| block.instructions().get(index))
                    .ok_or(BackendFailure::InvalidIr)?
                    .clone();
                self.emit_instruction(block_id, index, &instruction)?;
            }
        }
        if !tail {
            let spilled = self
                .dispatch
                .as_ref()
                .map(|dispatch| dispatch.spilled.clone())
                .unwrap_or_default();
            for (value, ty) in spilled {
                // A passed-through header parameter is this edge's argument.
                let source = carried
                    .iter()
                    .find(|(parameter, _)| *parameter == value)
                    .map_or(value, |(_, argument)| *argument);
                let slot = self.entry_slot(FunctionSlot::Spill(value))?;
                let ty = self.output.type_name(self.program, ty)?;
                let operand = self.value_name(source);
                writeln!(self.output, "  store {ty} {operand}, ptr {slot}")
                    .map_err(|_| BackendFailure::TextEmission)?;
            }
        }
        self.emit_place_edge(target, arguments, drops)?;
        let cursor = match cursor {
            Some(cursor) => Some(self.edge_cursor(&cursor, &carried, tail)?),
            None => None,
        };
        let list = self.dispatch_arguments(&carried, false, cursor.as_deref())?;
        self.output.symbol(symbol.clone());
        let call = if tail { "musttail call" } else { "call" };
        let text = if result == "void" {
            format!("  {call} {convention}void @{symbol}({list}){attribute}\n  ret void\n")
        } else {
            let temporary = self.next_temporary()?;
            format!(
                "  %{temporary} = {call} {convention}{result} @{symbol}({list}){attribute}\n  ret {result} %{temporary}\n"
            )
        };
        self.output.push_str(&text);
        Ok(true)
    }

    /// Emits the dispatch header's terminator: the handler load and the
    /// guaranteed tail call of the selected arm.
    /// Returns whether `block` was that header.
    pub(super) fn emit_dispatch_select(
        &mut self,
        block: IrBlockId,
        scrutinee: IrValueId,
        enum_type: IrEnumType,
    ) -> Result<bool, BackendFailure> {
        let Some(dispatch) = &self.dispatch else {
            return Ok(false);
        };
        if dispatch.part != Part::Header || block != dispatch.plan.header {
            return Ok(false);
        }
        let table = if dispatch.table_base {
            "%wf.dispatch.base".to_owned()
        } else {
            format!("@{}", dispatch.table_symbol)
        };
        let table_symbol = dispatch.table_symbol.clone();
        let entries = dispatch.plan.table.len();
        let result = dispatch.result.clone();
        let convention = dispatch.convention;
        let attribute = dispatch.attribute;
        let handler_word = dispatch.handler_word;
        let matched = dispatch.plan.matched;
        let cursor = dispatch.cursor.as_ref().map(|cursor| cursor.place);
        let slot = if let Some(word) = handler_word {
            let family = self
                .dispatch_layout
                .families(matched)
                .get(word)
                .ok_or(BackendFailure::InvalidIr)?;
            if family.handlers != dispatch.handlers_by_tag() {
                return Err(BackendFailure::InvalidIr);
            }
            let address = if let Some(place) = cursor {
                self.value_name(place)
            } else if matches!(self.value_type(scrutinee), Some(IrType::Address(_))) {
                self.value_name(scrutinee)
            } else {
                self.value_place(scrutinee)?
            };
            self.handler_word_pointer(matched, &address, word)?
        } else {
            self.materialize_operands([scrutinee])?;
            let (tag, tag_ty) = self.match_tag(scrutinee, enum_type)?;
            let slot = self.next_temporary()?;
            let index = self.next_temporary()?;
            self.output.symbol(table_symbol);
            // A two-variant tag-only enum's i1 must index as +1, not -1.
            if tag_ty == "i64" {
                writeln!(self.output, "  %{index} = add i64 {tag}, 0")?;
            } else {
                writeln!(self.output, "  %{index} = zext {tag_ty} {tag} to i64")?;
            }
            writeln!(
                self.output,
                "  %{slot} = getelementptr inbounds [{entries} x ptr], ptr {table}, i64 0, i64 %{index}"
            )?;
            format!("%{slot}")
        };
        let carried: Vec<(IrValueId, IrValueId)> = self
            .block(block)?
            .parameters()
            .iter()
            .map(|(parameter, _)| (*parameter, *parameter))
            .collect();
        let list = self.dispatch_arguments(&carried, true, None)?;
        let handler = self.next_temporary()?;
        let align = if handler_word.is_some() {
            self.handler_word_alignment(matched)?
        } else {
            8
        };
        let mut text = format!("  %{handler} = load ptr, ptr {slot}, align {align}\n");
        if result == "void" {
            text.push_str(&format!(
                "  musttail call {convention}void %{handler}({list}){attribute}\n  ret void\n"
            ));
        } else {
            let returned = self.next_temporary()?;
            text.push_str(&format!(
                "  %{returned} = musttail call {convention}{result} %{handler}({list}){attribute}\n  ret {result} %{returned}\n"
            ));
        }
        self.output.push_str(&text);
        Ok(true)
    }

    /// The parameters every part shares, with the checked facts of a pointer
    /// where `with_facts`; the dispatch function names the header values it
    /// recomputes apart from its own definitions of them.
    fn part_parameters(
        &self,
        part: Part,
        with_facts: bool,
    ) -> Result<(Vec<Parameter>, References), BackendFailure> {
        let dispatch = self.dispatch.as_ref().ok_or(BackendFailure::InvalidIr)?;
        let mut references = References::default();
        let mut parameters = Vec::new();
        if dispatch.destination {
            parameters.push(Parameter::named("ptr", RESULT_POINTER));
        }
        for (value, ty, role) in &dispatch.parameters {
            let ty = llvm_type_with_references(self.program, *ty, &mut references.types)?;
            let name = if part == Part::Header && *role == Role::HeaderValue {
                format!("%wf.dispatch.v{}", value.ordinal())
            } else {
                value_name(*value)
            };
            // A range arrives in the parts as its `{ ptr, i64 }` pair, which
            // carries no pointer attribute; only a pointer takes the facts.
            let facts = if with_facts && ty == "ptr" {
                dispatch.facts.get(value).map_or("", String::as_str)
            } else {
                ""
            };
            parameters.push(Parameter::named(format!("{ty}{facts}"), name));
        }
        if dispatch.table_base {
            parameters.push(Parameter::named("ptr", "%wf.dispatch.base"));
        }
        if dispatch.frame {
            parameters.push(Parameter::named("ptr", "%wf.frame"));
        }
        Ok((parameters, references))
    }

    /// The signature every part shares.
    fn part_signature(&self, symbol: &str, part: Part) -> Result<Signature, BackendFailure> {
        let dispatch = self.dispatch.as_ref().ok_or(BackendFailure::InvalidIr)?;
        let (parameters, references) = self.part_parameters(part, true)?;
        let mut signature = Signature::new(symbol, dispatch.result.clone(), parameters);
        signature.linkage = Linkage::Internal;
        signature.convention = dispatch.convention;
        signature.suffix.push_str(dispatch.attribute);
        signature.references = references;
        if part == Part::Header {
            signature.suffix.push_str(" alwaysinline");
        }
        Ok(signature)
    }

    /// Defines the function the enclosing function calls to reach the chain,
    /// where the parts carry the attribute of [`PartAbi`].
    ///
    /// A call under the attribute tells its caller that every register, RBP
    /// included, is clobbered, so its caller saves RBP around it. Where the
    /// enclosing function made that call itself, a program test under
    /// AddressSanitizer ended on signal 11, and with this function between
    /// them it passes; the cause was not established (research/investigations/
    /// match-dispatch/DESIGN.md, "Handler RBP preservation and tail targets on
    /// LLVM 22"). This function has the parts' convention without the attribute and
    /// saves RBP in its own entry, and the enclosing function calls it as it
    /// called the chain before the attribute. It repeats the parts' parameters
    /// one for one and so moves no register. It is never inlined and never
    /// turns its call into a jump, either of which would hand the clobbered
    /// RBP back to the enclosing function.
    fn emit_dispatch_entry(&mut self, module: &mut Module) -> Result<(), BackendFailure> {
        let dispatch = self.dispatch.as_ref().ok_or(BackendFailure::InvalidIr)?;
        if dispatch.attribute.is_empty() {
            return Ok(());
        }
        let (symbol, enter) = (dispatch.symbol.clone(), dispatch.enter_symbol.clone());
        let (result, convention, attribute) =
            (dispatch.result.clone(), dispatch.convention, dispatch.attribute);
        let (parameters, references) = self.part_parameters(Part::Arm, false)?;
        let list = parameters
            .iter()
            .map(Parameter::render)
            .collect::<Vec<_>>()
            .join(", ");
        let mut signature = Signature::new(enter, result.clone(), parameters);
        signature.linkage = Linkage::Internal;
        signature.convention = convention;
        signature.suffix.push_str(" noinline \"disable-tail-calls\"=\"true\"");
        signature.references = references;
        let mut body = FunctionBody::default();
        body.open_block("entry".to_owned());
        body.symbol(symbol.clone());
        let text = if result == "void" {
            format!("  call {convention}void @{symbol}({list}){attribute}\n  ret void\n")
        } else {
            format!(
                "  %wf.entered = call {convention}{result} @{symbol}({list}){attribute}\n  ret {result} %wf.entered\n"
            )
        };
        body.push_str(&text);
        module.define(signature.define(body, "")?);
        module.text("\n");
        Ok(())
    }

    /// Emits the dispatch function, every arm's function and the handler
    /// table after the enclosing function. A frame slot that the enclosing
    /// function never uses and whose contents no transfer carries (see
    /// `confined`) is the own allocation of each part that uses it, which
    /// the host can then remove; every other slot is reached through the
    /// shared frame.
    pub(super) fn emit_dispatch_parts(
        &mut self,
        module: &mut Module,
    ) -> Result<(), BackendFailure> {
        let enclosing_uses = std::mem::take(&mut *self.slot_uses.borrow_mut());
        let dispatch = self.dispatch.as_ref().ok_or(BackendFailure::InvalidIr)?;
        let header = dispatch.plan.header;
        let symbol = dispatch.symbol.clone();
        let arm_symbols = dispatch.arm_symbols.clone();
        let arms: Vec<(IrBlockId, Vec<bool>)> = dispatch.plan.arms.clone();
        let table = dispatch.plan.table.clone();
        let table_symbol = dispatch.table_symbol.clone();
        let dropped = dispatch.dropped.clone();
        let spilled = dispatch.spilled.clone();
        let pins = dispatch.pins.clone();
        let handler_word = dispatch.handler_word;
        let mut parts: Vec<(Signature, FunctionBody, HashSet<FunctionSlot>)> = Vec::new();

        self.set_part(Part::Header);
        self.output = FunctionBody::default();
        self.output.open_block("entry".to_owned());
        writeln!(self.output, "  br label %{}", block_label(header))
            .map_err(|_| BackendFailure::TextEmission)?;
        self.materialized.clear();
        self.output.open_block(block_label(header));
        let block = self.block(header)?.clone();
        let hoisted = self
            .dispatch
            .as_ref()
            .map(|dispatch| dispatch.hoisted.clone())
            .unwrap_or_default();
        // The header receives the matched element's address it would
        // otherwise form from the index.
        let carried_place = self
            .dispatch
            .as_ref()
            .and_then(|dispatch| dispatch.cursor.as_ref())
            .map(|cursor| cursor.instruction);
        for (index, instruction) in block.instructions().iter().enumerate() {
            if !hoisted.contains(&index) && Some(index) != carried_place {
                self.emit_part_instruction(header, index, instruction)?;
            }
        }
        self.emit_terminator(header, block.terminator())?;
        self.output.finish_ir_block(header)?;
        parts.push((
            self.part_signature(&symbol, Part::Header)?,
            std::mem::take(&mut self.output),
            std::mem::take(&mut *self.slot_uses.borrow_mut()),
        ));

        self.set_part(Part::Arm);
        // Each arm sets its own steps and joins; the next part starts again
        // from the loop's cursor.
        let entry_cursor = self
            .dispatch
            .as_ref()
            .and_then(|dispatch| dispatch.cursor.clone());
        let mut transported_joins = 0;
        for ((target, blocks), arm_symbol) in arms.iter().zip(&arm_symbols) {
            self.output = FunctionBody::default();
            self.incoming = self.collect_incoming(blocks)?;
            transported_joins += self.prepare_arm_cursor(blocks)?;
            self.output.open_block("entry".to_owned());
            writeln!(self.output, "  br label %{}", block_label(*target))
                .map_err(|_| BackendFailure::TextEmission)?;
            for (index, member) in self.function.blocks().iter().enumerate() {
                if !blocks[index] {
                    continue;
                }
                self.materialized.clear();
                let block_id =
                    IrBlockId::from_index(index).ok_or(BackendFailure::CounterOverflow)?;
                self.pin_names = self.cursor_failure_aliases(index);
                self.output.open_block(block_label(block_id));
                self.emit_block_parameters(block_id, member)?;
                if !self.emit_cursor_join_phi(block_id)? {
                    for (instruction_index, instruction) in member.instructions().iter().enumerate()
                    {
                        self.emit_part_instruction(block_id, instruction_index, instruction)?;
                    }
                    self.emit_terminator(block_id, member.terminator())?;
                }
                self.output.finish_ir_block(block_id)?;
                self.pin_names.clear();
            }
            if let Some(dispatch) = &mut self.dispatch {
                dispatch.cursor.clone_from(&entry_cursor);
            }
            parts.push((
                self.part_signature(arm_symbol, Part::Arm)?,
                std::mem::take(&mut self.output),
                std::mem::take(&mut *self.slot_uses.borrow_mut()),
            ));
        }

        if entry_cursor.is_some() {
            self.dispatch_ledger.push(format!(
                "{}: transports the matched element's address through {transported_joins} mixed joins",
                symbol.strip_suffix(".dispatch").unwrap_or(&symbol)
            ));
        }
        let across = self.storage.allocations_across(
            self.program,
            self.function,
            header.index(),
            self.sequential_clones.is_some(),
        )?;
        for (signature, mut body, uses) in parts {
            // The enclosing function also runs instructions the loop's
            // blocks hold (hoisted header values and pinned projections),
            // which the loop's value liveness does not place there.
            let locals: HashSet<FunctionSlot> = uses
                .iter()
                .copied()
                .filter(|key| !enclosing_uses.contains(key) && confined(*key, &across))
                .collect();
            let mut prelude =
                self.frame
                    .render_split(self.program, &mut body.references, false, &locals)?;
            for (value, ty) in &spilled {
                let slot = self.frame.slot(FunctionSlot::Spill(*value))?;
                let ty = llvm_type_with_references(self.program, *ty, &mut body.references.types)?;
                writeln!(prelude, "  {} = load {ty}, ptr {slot}", value_name(*value))
                    .map_err(|_| BackendFailure::TextEmission)?;
            }
            for (value, ty) in &dropped {
                let ty = llvm_type_with_references(self.program, *ty, &mut body.references.types)?;
                writeln!(prelude, "  {} = freeze {ty} poison", value_name(*value))
                    .map_err(|_| BackendFailure::TextEmission)?;
            }
            for (parameter, canonical) in &pins {
                let slot = pin_slot_name(*parameter);
                writeln!(prelude, "  {slot} = alloca ptr")
                    .and_then(|()| {
                        writeln!(
                            prelude,
                            "  store ptr {}, ptr {slot}",
                            value_name(*canonical)
                        )
                    })
                    .map_err(|_| BackendFailure::TextEmission)?;
            }
            module.define(signature.define(body, &prelude)?);
            module.text("\n");
        }
        self.emit_dispatch_entry(module)?;

        if handler_word.is_some() {
            return Ok(());
        }
        let mut references = References::default();
        let entries = table
            .iter()
            .map(|arm| {
                let name = &arm_symbols[*arm];
                references.symbols.insert(name.clone());
                format!("ptr @{name}")
            })
            .collect::<Vec<_>>()
            .join(", ");
        module.global(
            table_symbol,
            "unnamed_addr constant",
            format!("[{} x ptr]", table.len()),
            format!("[{entries}]"),
            None,
            references,
        );
        Ok(())
    }

    /// What the loop cannot change. A header parameter is passed through
    /// when every edge back to the header gives it its own value, and a value
    /// defined before the loop and read inside it cannot change either: both
    /// are candidates for what follows, and a reference the loop reads
    /// without any header parameter carrying it is the second kind. A header
    /// parameter holds a read-only reference when the one edge into the loop
    /// gives it one of the function's read-only reference parameters, whose
    /// referents the function does not write [EFF-2, EFF-5]; such a
    /// parameter read directly is a read-only reference itself. A header
    /// instruction that projects a box's referent or reads a container's
    /// measure through such a reference, or through a value so hoisted, is
    /// hoisted into the enclosing function. A passed-through parameter
    /// nothing else in the loop reads is dropped, and a candidate holding
    /// the same pointer as a function parameter carries that parameter's
    /// checked facts.
    fn loop_invariants(
        &self,
        plan: &DispatchLoop,
        header: &IrBlock,
        reachable: &[bool],
    ) -> LoopInvariants {
        let mut result = LoopInvariants::default();
        let blocks = self.function.blocks();
        let parameters: Vec<IrValueId> = header
            .parameters()
            .iter()
            .map(|(value, _)| *value)
            .collect();
        let mut entries = Vec::new();
        let mut backedges = Vec::new();
        for (index, block) in blocks.iter().enumerate() {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = block.terminator()
                && *target == plan.header
                && reachable[index]
            {
                if plan.region[index] {
                    backedges.push(arguments.clone());
                } else {
                    entries.push(arguments.clone());
                }
            }
        }
        let [entry] = entries.as_slice() else {
            return result;
        };
        // A block parameter inside the loop whose every incoming value is the
        // same value, as at the join of an `if` in an arm, is that value.
        let mut incoming: HashMap<IrValueId, Vec<IrValueId>> = HashMap::new();
        for (index, block) in blocks.iter().enumerate() {
            if !plan.region[index] {
                continue;
            }
            if let IrTerminator::Jump {
                target, arguments, ..
            } = block.terminator()
                && plan.region[target.index()]
            {
                for ((parameter, _), argument) in
                    blocks[target.index()].parameters().iter().zip(arguments)
                {
                    incoming.entry(*parameter).or_default().push(*argument);
                }
            }
        }
        let mut same: HashMap<IrValueId, IrValueId> = HashMap::new();
        loop {
            let mut changed = false;
            for (parameter, arguments) in &incoming {
                let roots: HashSet<IrValueId> = arguments
                    .iter()
                    .map(|argument| *same.get(argument).unwrap_or(argument))
                    .collect();
                if let [root] = roots.into_iter().collect::<Vec<_>>().as_slice()
                    && root != parameter
                    && same.get(parameter) != Some(root)
                {
                    same.insert(*parameter, *root);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let root = |value: &IrValueId| *same.get(value).unwrap_or(value);
        let passed_through: Vec<bool> = (0..parameters.len())
            .map(|position| {
                backedges.iter().all(|arguments| {
                    arguments.get(position).map(root) == Some(parameters[position])
                })
            })
            .collect();
        result.passed_through = parameters
            .iter()
            .zip(&passed_through)
            .filter(|(_, through)| **through)
            .map(|(parameter, _)| *parameter)
            .collect();
        let function_parameters: Vec<IrValueId> = self
            .function
            .parameters()
            .iter()
            .map(|(value, _)| *value)
            .collect();
        let readonly: HashSet<IrValueId> = self
            .function
            .readonly_reference_parameters
            .iter()
            .copied()
            .collect();
        let mut rooted: HashSet<IrValueId> = HashSet::new();
        for (position, parameter) in parameters.iter().enumerate() {
            // A parameter held in a frame slot is no SSA value the enclosing
            // function could name for the hoisted work.
            if !passed_through[position] || self.storage.slot(*parameter).is_some() {
                continue;
            }
            let Some(argument) = entry.get(position) else {
                continue;
            };
            if readonly.contains(argument) {
                rooted.insert(*parameter);
            }
            if let Some(index) = function_parameters
                .iter()
                .position(|value| value == argument)
                && let Some((_, ty)) = self.function.parameters().get(index)
                && let Ok(facts) = self.reference_parameter_facts(index, *ty)
                && !facts.is_empty()
            {
                result.facts.insert(*parameter, facts);
            }
        }
        for value in &plan.invariants {
            if readonly.contains(value) {
                rooted.insert(*value);
            }
            // A function parameter the loop reads directly reaches the parts
            // with the facts it has in the function, as a header parameter
            // holding the same pointer does.
            if self.storage.slot(*value).is_none()
                && let Some(index) = function_parameters
                    .iter()
                    .position(|parameter| parameter == value)
                && let Some((_, ty)) = self.function.parameters().get(index)
                && let Ok(facts) = self.reference_parameter_facts(index, *ty)
                && !facts.is_empty()
            {
                result.facts.insert(*value, facts);
            }
        }
        for (index, instruction) in header.instructions().iter().enumerate() {
            let IrInstruction::Define {
                result: value,
                operation,
                ..
            } = instruction
            else {
                continue;
            };
            let hoist = match operation {
                crate::IrOperation::ProjectAddress {
                    address,
                    projection: crate::IrPlaceStep::BoxReferent { .. },
                } if rooted.contains(address) => {
                    rooted.insert(*value);
                    true
                }
                crate::IrOperation::ContainerMeasure { container, .. }
                    if rooted.contains(container) =>
                {
                    true
                }
                _ => false,
            };
            if hoist {
                result.hoisted.push(index);
                result.hoisted_values.insert(*value);
            }
        }
        // What the loop still reads once the hoisted work leaves it: the
        // header's remaining instructions and terminator and every block of
        // the loop, apart from a back edge's argument for a parameter every
        // back edge passes through, which is that parameter's own value, and
        // a join's argument for a parameter nothing reads.
        // Lowering hands every binding in scope to each join inside the loop,
        // so a binding the loop never uses still reaches the joins.
        let mut reads: HashSet<IrValueId> = HashSet::new();
        for (index, instruction) in header.instructions().iter().enumerate() {
            if !result.hoisted.contains(&index) {
                reads.extend(instruction.operands());
            }
        }
        reads.extend(header.terminator().operands());
        let mut joins: Vec<(usize, &[IrValueId])> = Vec::new();
        for (index, block) in blocks.iter().enumerate() {
            if !plan.region[index] {
                continue;
            }
            for instruction in block.instructions() {
                reads.extend(instruction.operands());
            }
            match block.terminator() {
                IrTerminator::Jump {
                    target,
                    arguments,
                    drops,
                } if *target == plan.header => {
                    for (position, argument) in arguments.iter().enumerate() {
                        if !passed_through.get(position).copied().unwrap_or(false) {
                            reads.insert(*argument);
                        }
                    }
                    reads.extend(drops.iter().map(|drop| drop.operand()));
                }
                IrTerminator::Jump {
                    target,
                    arguments,
                    drops,
                } if plan.region[target.index()] => {
                    joins.push((target.index(), arguments));
                    reads.extend(drops.iter().map(|drop| drop.operand()));
                }
                terminator => reads.extend(terminator.operands()),
            }
        }
        loop {
            let mut changed = false;
            for (target, arguments) in &joins {
                for ((parameter, _), argument) in
                    blocks[*target].parameters().iter().zip(*arguments)
                {
                    if reads.contains(parameter) {
                        changed |= reads.insert(*argument);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // The references the loop may keep one box of: the header parameters
        // it passes through, and the values it reads that are defined before
        // it (which have no place among the header's parameters).
        // A candidate the loop uses only to project its box's referent, to
        // hand on unchanged to a join's parameter that is the same value or
        // to its own place on a back edge, or to hand to a non-waiting callee
        // whose formal writes only below the box's content, keeps one box
        // for the whole loop: nothing in the loop can replace that box, and
        // no other reference reaches it [EFF-5]. Its projections are hoisted,
        // and such a callee receives a part-local slot holding the hoisted
        // box.
        let mut candidates: Vec<(Option<usize>, IrValueId)> = parameters
            .iter()
            .enumerate()
            .filter(|(position, parameter)| {
                passed_through[*position] && self.storage.slot(**parameter).is_none()
            })
            .map(|(position, parameter)| (Some(position), *parameter))
            .collect();
        candidates.extend(
            plan.invariants
                .iter()
                .filter(|value| self.storage.slot(**value).is_none())
                .map(|value| (None, *value)),
        );
        for (position, parameter) in &candidates {
            // The address of a frame slot is derived again in every part, so a
            // part that drops the owner it addresses on the way out of the
            // loop needs no copy of it, and leaves the box it held until then
            // unchanged for the loop's other reads.
            let frame_owned = self
                .frame
                .slots
                .contains_key(&FunctionSlot::Address(*parameter));
            let mut projections: Vec<(usize, usize, IrValueId)> = Vec::new();
            let mut kept_arguments: Vec<IrValueId> = Vec::new();
            let mut pinned = true;
            let blocks_in_loop = blocks
                .iter()
                .enumerate()
                .filter(|(index, _)| plan.region[*index] || *index == plan.header.index());
            for (index, block) in blocks_in_loop {
                for (position_in_block, instruction) in block.instructions().iter().enumerate() {
                    let operands = instruction.operands();
                    if !operands.iter().any(|value| root(value) == *parameter) {
                        continue;
                    }
                    match instruction {
                        IrInstruction::Define {
                            result: value,
                            operation:
                                crate::IrOperation::ProjectAddress {
                                    address,
                                    projection: crate::IrPlaceStep::BoxReferent { .. },
                                },
                            ..
                        } if root(address) == *parameter && operands.len() == 1 => {
                            projections.push((index, position_in_block, *value));
                        }
                        IrInstruction::Define {
                            operation:
                                crate::IrOperation::Call {
                                    function,
                                    arguments,
                                },
                            ..
                        } if self.callee_keeps_box(*function, arguments, |value| {
                            root(value) == *parameter
                        }) =>
                        {
                            kept_arguments.extend(
                                arguments
                                    .iter()
                                    .copied()
                                    .filter(|argument| root(argument) == *parameter),
                            );
                        }
                        _ => pinned = false,
                    }
                }
                match block.terminator() {
                    IrTerminator::Jump {
                        target,
                        arguments,
                        drops,
                    } => {
                        let target_parameters = blocks[target.index()].parameters();
                        for (argument_position, argument) in arguments.iter().enumerate() {
                            if root(argument) != *parameter {
                                continue;
                            }
                            let onward = target_parameters
                                .get(argument_position)
                                .map(|(value, _)| *value);
                            let own_place =
                                *target == plan.header && Some(argument_position) == *position;
                            let alias = plan.region[target.index()]
                                && onward.is_some_and(|value| root(&value) == *parameter);
                            pinned &= own_place || alias;
                        }
                        let leaves = !plan.region[target.index()] && *target != plan.header;
                        pinned &= (frame_owned && leaves)
                            || !drops.iter().any(|drop| root(&drop.operand()) == *parameter);
                    }
                    IrTerminator::Return { value, drops } => {
                        pinned &= root(value) != *parameter
                            && (frame_owned
                                || !drops.iter().any(|drop| root(&drop.operand()) == *parameter));
                    }
                    terminator => {
                        pinned &= !terminator
                            .operands()
                            .iter()
                            .any(|value| root(value) == *parameter);
                    }
                }
            }
            if !pinned || projections.is_empty() {
                continue;
            }
            // Every projection of this reference is now computed before the
            // loop, whether by the read-only rule above or here, so what is
            // left of it in the loop only passes it on to itself.
            let hoisted_already = projections
                .iter()
                .filter(|(_, _, projected)| result.hoisted_values.contains(projected))
                .count();
            if hoisted_already == projections.len() {
                result.unread.insert(*parameter);
                let canonical = projections[0].2;
                result.pin(*parameter, canonical, &kept_arguments);
                continue;
            }
            if hoisted_already > 0 {
                // The header's hoisted projection stands for the arms' ones.
                let Some(canonical) = projections
                    .iter()
                    .map(|(_, _, projected)| *projected)
                    .find(|projected| result.hoisted_values.contains(projected))
                else {
                    continue;
                };
                for (_, _, projected) in &projections {
                    if !result.hoisted_values.contains(projected) {
                        result.replaced.insert(*projected, canonical);
                    }
                }
                result.unread.insert(*parameter);
                if !result.passed.contains(&canonical) {
                    result.passed.push(canonical);
                }
                result.pin(*parameter, canonical, &kept_arguments);
                continue;
            }
            result.unread.insert(*parameter);
            let (block, index, canonical) = projections[0];
            for (_, _, projected) in &projections {
                result.replaced.insert(*projected, canonical);
            }
            result.pinned.push((*parameter, block, index));
            result.passed.push(canonical);
            result.pin(*parameter, canonical, &kept_arguments);
        }
        for (position, parameter) in parameters.iter().enumerate() {
            if passed_through[position]
                && (!reads.contains(parameter) || result.unread.contains(parameter))
            {
                result.dropped.insert(*parameter);
            }
        }
        let pinned_passed = std::mem::take(&mut result.passed);
        result.passed = result
            .hoisted
            .iter()
            .filter_map(|index| match header.instructions().get(*index) {
                Some(IrInstruction::Define { result: value, .. }) if reads.contains(value) => {
                    Some(*value)
                }
                _ => None,
            })
            .collect();
        // A pinned canonical may also be a hoisted value the loop reads.
        for value in pinned_passed {
            if !result.passed.contains(&value) {
                result.passed.push(value);
            }
        }
        result
    }

    /// Whether a call hands every argument `names` selects to a formal whose
    /// declared writes all lie below its referent's box content, so the
    /// call cannot replace that box [EFF-1, EFF-5]; a waiting callee never
    /// qualifies, its call being a transfer rather than an ordinary call.
    fn callee_keeps_box(
        &self,
        function: u32,
        arguments: &[IrValueId],
        names: impl Fn(&IrValueId) -> bool,
    ) -> bool {
        let Some(callee) = self.program.functions().get(function as usize) else {
            return false;
        };
        if callee.waits() {
            return false;
        }
        let keeping: HashSet<IrValueId> = callee
            .box_keeping_reference_parameters
            .iter()
            .copied()
            .collect();
        let mut any = false;
        for (position, argument) in arguments.iter().enumerate() {
            if !names(argument) {
                continue;
            }
            let Some((formal, _)) = callee.parameters().get(position) else {
                return false;
            };
            if !keeping.contains(formal) {
                return false;
            }
            any = true;
        }
        any
    }

    /// Emits one instruction of a part: a hoisted box-referent projection is
    /// the parameter the part receives, and another projection of the same
    /// box is a name for it.
    fn emit_part_instruction(
        &mut self,
        block: IrBlockId,
        index: usize,
        instruction: &IrInstruction,
    ) -> Result<(), BackendFailure> {
        if let IrInstruction::Define { result, .. } = instruction
            && let Some(canonical) = self
                .dispatch
                .as_ref()
                .and_then(|dispatch| dispatch.replaced.get(result).copied())
        {
            if canonical != *result {
                writeln!(
                    self.output,
                    "  {} = select i1 true, ptr {}, ptr {}",
                    value_name(*result),
                    value_name(canonical),
                    value_name(canonical)
                )
                .map_err(|_| BackendFailure::TextEmission)?;
            }
            return Ok(());
        }
        if let IrInstruction::Define {
            operation: crate::IrOperation::Call { arguments, .. },
            ..
        } = instruction
        {
            let renamed: Vec<(IrValueId, IrValueId)> = self
                .dispatch
                .as_ref()
                .map(|dispatch| {
                    arguments
                        .iter()
                        .filter_map(|argument| {
                            dispatch
                                .pin_arguments
                                .get(argument)
                                .map(|parameter| (*argument, *parameter))
                        })
                        .collect()
                })
                .unwrap_or_default();
            if !renamed.is_empty() {
                let saved_names = self.pin_names.clone();
                for (argument, parameter) in &renamed {
                    self.pin_names.insert(*argument, pin_slot_name(*parameter));
                }
                let emitted = self.emit_instruction(block, index, instruction);
                self.pin_names = saved_names;
                return emitted;
            }
        }
        self.emit_instruction(block, index, instruction)
    }

    /// The header instruction that addresses the matched element, which the
    /// arms read through that address, by a carried index into a run of
    /// slots at an address the loop cannot change (see [`Cursor`]).
    fn element_cursor(
        &self,
        header: &IrBlock,
        parameters: &[(IrValueId, IrType, Role)],
    ) -> Result<Option<Cursor>, BackendFailure> {
        let role = |value: IrValueId| {
            parameters
                .iter()
                .find(|(parameter, _, _)| *parameter == value)
                .map(|(_, _, role)| *role)
        };
        let IrTerminator::Match { scrutinee, .. } = header.terminator() else {
            return Ok(None);
        };
        // The matched element: the scrutinee's place, or the scrutinee
        // itself where it is an address.
        let matched = header
            .instructions()
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation: crate::IrOperation::Load { address, .. },
                    ..
                } if result == scrutinee => Some(*address),
                _ => None,
            })
            .unwrap_or(*scrutinee);
        for (instruction, defined) in header.instructions().iter().enumerate() {
            let IrInstruction::Define {
                result,
                ty: IrType::Address(referent),
                operation:
                    crate::IrOperation::ProjectAddress {
                        address,
                        projection:
                            crate::IrPlaceStep::RunElement {
                                offset,
                                target_domain,
                            },
                    },
            } = defined
            else {
                continue;
            };
            if *result == matched
                && role(*result) == Some(Role::HeaderValue)
                && role(*offset) == Some(Role::Carried)
                && matches!(role(*address), Some(Role::Hoisted | Role::Invariant))
                && self.run_slots_follow_address(*address)?
            {
                return Ok(Some(Cursor {
                    place: *result,
                    index: *offset,
                    steps: self.index_steps(*offset, None),
                    joins: Vec::new(),
                    run: *address,
                    instruction,
                    element: referent.ty(),
                    target_domain: *target_domain,
                }));
            }
        }
        Ok(None)
    }

    /// Resolve equal-input parameters through arm-local forwarding joins.
    /// Only roots defined outside these parameters seed the closure: a cycle
    /// cannot manufacture a dominating value for an early failure edge.
    fn cursor_join_roots(&self, blocks: &[bool]) -> HashMap<IrValueId, IrValueId> {
        let parameters: HashSet<IrValueId> = self
            .function
            .blocks()
            .iter()
            .enumerate()
            .filter(|(at, _)| blocks[*at])
            .flat_map(|(_, block)| block.parameters().iter().map(|(value, _)| *value))
            .collect();
        let mut roots = HashMap::new();
        loop {
            let before = roots.len();
            for (at, block) in self.function.blocks().iter().enumerate() {
                if !blocks[at] || self.incoming[at].is_empty() {
                    continue;
                }
                for (position, (parameter, _)) in block.parameters().iter().enumerate() {
                    if roots.contains_key(parameter) {
                        continue;
                    }
                    let root = |value: IrValueId| {
                        if parameters.contains(&value) {
                            roots.get(&value).copied()
                        } else {
                            Some(value)
                        }
                    };
                    let first = self.incoming[at][0].arguments.get(position).copied();
                    if let Some(first) = first.and_then(root)
                        && self.incoming[at].iter().all(|edge| {
                            edge.arguments.get(position).copied().and_then(root) == Some(first)
                        })
                    {
                        roots.insert(*parameter, first);
                    }
                }
            }
            if roots.len() == before {
                return roots;
            }
        }
    }

    /// Sets the cursor's steps and transported joins to those of the arm
    /// whose blocks are `blocks`, returning how many joins it transports.
    /// The steps see only the predecessors this arm reaches, so a join that
    /// another arm also enters can still keep this arm's constant step.
    fn prepare_arm_cursor(&mut self, blocks: &[bool]) -> Result<usize, BackendFailure> {
        let Some((index, header)) = self.dispatch.as_ref().and_then(|dispatch| {
            let cursor = dispatch.cursor.as_ref()?;
            Some((cursor.index, dispatch.plan.header))
        }) else {
            return Ok(0);
        };
        let steps = self.index_steps(index, Some(blocks));
        let joins = self.cursor_joins(blocks, header, index, &steps)?;
        let transported = joins.len();
        let cursor = self
            .dispatch
            .as_mut()
            .and_then(|dispatch| dispatch.cursor.as_mut())
            .ok_or(BackendFailure::InvalidIr)?;
        cursor.steps = steps;
        cursor.joins = joins;
        Ok(transported)
    }

    /// The joins of an arm whose existing, pure bounds test moves onto their
    /// incoming edges, so that a pointer join carries the matched element's
    /// address beside the index. Each successful predecessor forms its
    /// address after its own copy of the test; the immediate success edge
    /// already has the header's checked target domain, and substituting each
    /// incoming value in the pure comparison leaves exactly the hypotheses
    /// the join established, so no test is added. The bound can be the run's
    /// length or a previously justified tighter bound: the existing header
    /// obligation, not a guessed bound, is the authority.
    fn cursor_joins(
        &self,
        blocks: &[bool],
        header: IrBlockId,
        cursor: IrValueId,
        steps: &HashMap<IrValueId, u64>,
    ) -> Result<Vec<CursorJoin>, BackendFailure> {
        let roots = self.cursor_join_roots(blocks);
        let mut joins = Vec::new();
        for (at, block) in self.function.blocks().iter().enumerate() {
            if !blocks[at] {
                continue;
            }
            // A known step already moves the received address.
            let Some(guard) = guard_shape(block).filter(|guard| !steps.contains_key(&guard.index))
            else {
                continue;
            };
            if !self.guard_only_branches(blocks, at, guard.test)
                || !self.success_continues(&guard, header, cursor)?
                || !self.mixed_incoming(at, &guard, steps, header)
            {
                continue;
            }
            let Some((failure_blocks, failure_aliases)) =
                self.failure_continuation(at, &guard, header, &roots)
            else {
                continue;
            };
            joins.push(CursorJoin {
                block: IrBlockId::from_index(at).ok_or(BackendFailure::CounterOverflow)?,
                guard,
                failure_blocks,
                failure_aliases,
            });
        }
        Ok(joins)
    }

    /// Whether only the join's own branch reads the test's result: the
    /// join's comparison is not emitted, so no other read may remain.
    fn guard_only_branches(&self, blocks: &[bool], join: usize, test: IrValueId) -> bool {
        !self
            .function
            .blocks()
            .iter()
            .enumerate()
            .any(|(at, member)| {
                blocks[at]
                    && at != join
                    && (member
                        .instructions()
                        .iter()
                        .any(|instruction| instruction.operands().contains(&test))
                        || member.terminator().operands().contains(&test))
            })
    }

    /// Whether the success target is an empty block that jumps to the header
    /// with the tested index as the header's index: the header's checked
    /// target domain then covers exactly the value each predecessor tests,
    /// so the address formed after that test needs no other check.
    fn success_continues(
        &self,
        guard: &JoinGuard,
        header: IrBlockId,
        cursor: IrValueId,
    ) -> Result<bool, BackendFailure> {
        let success = self.block(guard.success)?;
        let IrTerminator::Jump {
            target, arguments, ..
        } = success.terminator()
        else {
            return Ok(false);
        };
        if !success.instructions().is_empty() || *target != header {
            return Ok(false);
        }
        let position = self
            .block(header)?
            .parameters()
            .iter()
            .position(|(value, _)| *value == cursor);
        Ok(position.is_some_and(|position| arguments.get(position) == Some(&guard.index)))
    }

    /// Whether the join is mixed and outside every cycle of the arm: two or
    /// more incoming edges, each passing every parameter, one of them a known
    /// constant step of the received index, and no predecessor the join
    /// reaches. A cycle could revisit the join with an index from a later
    /// visit, which is no step from this arm's received address.
    fn mixed_incoming(
        &self,
        join: usize,
        guard: &JoinGuard,
        steps: &HashMap<IrValueId, u64>,
        header: IrBlockId,
    ) -> bool {
        let incoming = &self.incoming[join];
        let parameters = self.function.blocks()[join].parameters().len();
        if incoming.len() < 2
            || incoming
                .iter()
                .any(|edge| edge.arguments.len() != parameters)
            || !incoming
                .iter()
                .any(|edge| steps.contains_key(&edge.arguments[guard.position]))
        {
            return false;
        }
        let cycle = reach(self.function, &[join], header.index());
        !incoming.iter().any(|edge| cycle[edge.predecessor.index()])
    }

    /// The failure path's blocks and, for each join parameter every incoming
    /// edge supplies from one dominating source, that source, when each
    /// predecessor can branch to the path directly: it shares no block with
    /// the success path, never returns to the join or the header, and reads
    /// only parameters with such a source, resolved through nested
    /// forwarding joins. A varying value or a shared continuation keeps the
    /// ordinary run-based path.
    fn failure_continuation(
        &self,
        join: usize,
        guard: &JoinGuard,
        header: IrBlockId,
        roots: &HashMap<IrValueId, IrValueId>,
    ) -> Option<(Vec<bool>, HashMap<IrValueId, IrValueId>)> {
        let header = header.index();
        let success_blocks = reach(self.function, &[guard.success.index()], header);
        let failure_blocks = reach(self.function, &[guard.failure.index()], header);
        if failure_blocks[join]
            || success_blocks
                .iter()
                .zip(&failure_blocks)
                .any(|(success, failure)| *success && *failure)
            || self
                .function
                .blocks()
                .iter()
                .enumerate()
                .any(|(at, member)| failure_blocks[at] && successors(member).contains(&header))
        {
            return None;
        }
        let root = |value: IrValueId| roots.get(&value).copied().unwrap_or(value);
        let incoming = &self.incoming[join];
        let parameters = self.function.blocks()[join].parameters();
        let mut aliases = HashMap::new();
        for (at, (parameter, _)) in parameters.iter().enumerate() {
            let first = root(incoming[0].arguments[at]);
            if incoming
                .iter()
                .all(|edge| root(edge.arguments[at]) == first)
            {
                aliases.insert(*parameter, first);
            }
        }
        // No read of the test itself is checked here: the failure path lies
        // inside the arm and excludes the join, where `guard_only_branches`
        // already refused one.
        let mut reads = BTreeSet::new();
        for (at, member) in self.function.blocks().iter().enumerate() {
            if failure_blocks[at] {
                used_values(member, &mut reads);
            }
        }
        if parameters
            .iter()
            .any(|(value, _)| reads.contains(value) && !aliases.contains_key(value))
        {
            return None;
        }
        Some((failure_blocks, aliases))
    }

    /// The transported join at `block` in the arm being emitted.
    fn arm_cursor_join(&self, block: IrBlockId) -> Option<&CursorJoin> {
        self.dispatch
            .as_ref()?
            .cursor
            .as_ref()?
            .joins
            .iter()
            .find(|join| join.block == block)
    }

    /// The source values a failure-path block reads in place of the join
    /// parameters every incoming edge supplies alike, since a predecessor
    /// branches to that path without passing the join.
    fn cursor_failure_aliases(&self, block: usize) -> HashMap<IrValueId, String> {
        self.dispatch
            .as_ref()
            .and_then(|dispatch| dispatch.cursor.as_ref())
            .into_iter()
            .flat_map(|cursor| &cursor.joins)
            .filter(|join| join.failure_blocks[block])
            .flat_map(|join| &join.failure_aliases)
            .map(|(parameter, source)| (*parameter, value_name(*source)))
            .collect()
    }

    /// Emits a transported join as the phi of its predecessors' addresses
    /// and a branch to its success; its test moved onto those predecessors.
    /// Returns whether `block` was such a join.
    fn emit_cursor_join_phi(&mut self, block: IrBlockId) -> Result<bool, BackendFailure> {
        let Some((index, success)) = self
            .arm_cursor_join(block)
            .map(|join| (join.guard.index, join.guard.success))
        else {
            return Ok(false);
        };
        write!(self.output, "  {} = phi ptr ", joined_cursor_name(index))?;
        for (at, edge) in self.incoming[block.index()].iter().enumerate() {
            if at != 0 {
                self.output.push_str(", ");
            }
            self.output.incoming(
                predecessor_cursor_name(index, edge.predecessor),
                edge.predecessor,
            );
        }
        self.output.push('\n');
        self.output.terminator();
        writeln!(self.output, "  br label %{}", block_label(success))?;
        Ok(true)
    }

    /// Ends a jump into a transported join, after the edge's storage
    /// transfers and drops: the join's test of this edge's index, a failure
    /// entering the join's original failure path, and on success this edge's
    /// address of the matched element. Returns whether `target` was such a
    /// join.
    pub(super) fn emit_cursor_join_edge(
        &mut self,
        block: IrBlockId,
        target: IrBlockId,
        arguments: &[IrValueId],
    ) -> Result<bool, BackendFailure> {
        let Some((index, bound, failure)) = self
            .arm_cursor_join(target)
            .map(|join| (join.guard.index, join.guard.bound, join.guard.failure))
        else {
            return Ok(false);
        };
        let parameters = self.block(target)?.parameters();
        let argument = |value: IrValueId| {
            parameters
                .iter()
                .position(|(parameter, _)| *parameter == value)
                .map_or(value, |position| arguments[position])
        };
        let (offset, bound) = (argument(index), argument(bound));
        let predicate = self.next_temporary()?;
        let qualified = format!(
            "wf.cursor.v{}.from.b{}.valid",
            index.ordinal(),
            block.index()
        );
        writeln!(
            self.output,
            "  %{predicate} = icmp ult i64 {}, {}\n  br i1 %{predicate}, label %{qualified}, label %{}",
            self.value_name(offset),
            self.value_name(bound),
            block_label(failure)
        )?;
        self.output.open_block(qualified);
        let cursor = self
            .dispatch
            .as_ref()
            .and_then(|dispatch| dispatch.cursor.clone())
            .ok_or(BackendFailure::InvalidIr)?;
        // Formed before the success edge's drops, which cannot end the run:
        // the loop cannot change it.
        let address = self.edge_cursor(&cursor, &[(cursor.index, offset)], true)?;
        writeln!(
            self.output,
            "  {} = getelementptr i8, ptr {address}, i64 0",
            predecessor_cursor_name(index, block),
        )?;
        // The join's phis may take a record slot from this edge's exit block.
        self.output.terminator();
        writeln!(self.output, "  br label %{}", block_label(target))?;
        Ok(true)
    }

    /// The matched element's address for the index an edge into the header
    /// gives it. Entering the loop, it is the run's element at that index.
    /// An edge back to the header reuses the received address for the same
    /// index, moves it for a known constant step, or uses a qualified join
    /// pointer. Every other index forms its address from the run just as
    /// the entering edge does.
    fn edge_cursor(
        &mut self,
        cursor: &Cursor,
        carried: &[(IrValueId, IrValueId)],
        tail: bool,
    ) -> Result<String, BackendFailure> {
        let argument = carried
            .iter()
            .find(|(parameter, _)| *parameter == cursor.index)
            .map(|(_, argument)| *argument)
            .ok_or(BackendFailure::InvalidIr)?;
        if tail && cursor.joins.iter().any(|join| join.guard.index == argument) {
            return Ok(joined_cursor_name(argument));
        }
        if tail && let Some(step) = cursor.steps.get(&argument) {
            if *step == 0 {
                return Ok(self.value_name(cursor.place));
            }
            let moved = self.next_temporary()?;
            let element = self.output.type_name(self.program, cursor.element)?;
            let step = step.to_string();
            let scaled = self.element_address_index(cursor.element, &step)?;
            writeln!(
                self.output,
                "  %{moved} = getelementptr {element}, ptr {}, i64 {scaled}",
                self.value_name(cursor.place)
            )
            .map_err(|_| BackendFailure::TextEmission)?;
            return Ok(format!("%{moved}"));
        }
        self.run_element_place(cursor.run, argument, cursor.element, cursor.target_domain)
    }

    /// Finds direct additions of a nonnegative integer constant at most
    /// `u32::MAX` to the cursor index, in either operand order, including the
    /// index itself at step zero and joins whose incoming values all have
    /// the same constant step. With nonzero stride, the valid index is
    /// below the signed address limit, so these additions cannot wrap u64;
    /// zero stride uses address index zero. Larger constants keep the
    /// run-based addressing path.
    fn index_steps(&self, index: IrValueId, region: Option<&[bool]>) -> HashMap<IrValueId, u64> {
        let definitions: HashMap<IrValueId, &crate::IrOperation> = self
            .function
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
            .filter_map(|instruction| match instruction {
                IrInstruction::Define {
                    result, operation, ..
                } => Some((*result, operation)),
                _ => None,
            })
            .collect();
        let constant = |value: &IrValueId| match definitions.get(value) {
            Some(crate::IrOperation::Constant(crate::IrConstant::Integer { bits, .. }))
                if *bits <= u64::from(u32::MAX) =>
            {
                Some(*bits)
            }
            _ => None,
        };
        // A block parameter whose incoming values all have one constant
        // step keeps that step; only a jump passes block arguments. Arm
        // emission considers only the predecessors that its part reaches.
        let blocks = self.function.blocks();
        let mut incoming: HashMap<IrValueId, Vec<IrValueId>> = HashMap::new();
        for (at, block) in blocks.iter().enumerate() {
            if region.is_some_and(|region| !region[at]) {
                continue;
            }
            if let IrTerminator::Jump {
                target, arguments, ..
            } = block.terminator()
                && let Some(target) = blocks.get(target.index())
            {
                for ((parameter, _), argument) in target.parameters().iter().zip(arguments) {
                    incoming.entry(*parameter).or_default().push(*argument);
                }
            }
        }
        let mut steps = HashMap::from([(index, 0)]);
        loop {
            let before = steps.len();
            for (parameter, arguments) in &incoming {
                if *parameter == index || steps.contains_key(parameter) {
                    continue;
                }
                if let Some(first) = arguments
                    .first()
                    .and_then(|value| steps.get(value))
                    .copied()
                    && arguments
                        .iter()
                        .all(|value| steps.get(value) == Some(&first))
                {
                    steps.insert(*parameter, first);
                }
            }
            for (result, operation) in &definitions {
                let crate::IrOperation::Integer {
                    operation:
                        crate::IrIntegerOperation::AddExact
                        | crate::IrIntegerOperation::AddChecked
                        | crate::IrIntegerOperation::AddDefined
                        | crate::IrIntegerOperation::AddWrap,
                    arguments,
                    ..
                } = operation
                else {
                    continue;
                };
                // Keep the existing direct-step domain: an arbitrary
                // changing index is never turned into a cursor delta.
                let step = match arguments.as_slice() {
                    [left, right] if steps.get(left) == Some(&0) => constant(right),
                    [left, right] if steps.get(right) == Some(&0) => constant(left),
                    _ => None,
                };
                if let Some(step) = step {
                    steps.insert(*result, step);
                }
            }
            if steps.len() == before {
                break;
            }
        }
        steps
    }

    /// Counts each value's reading arms after projection and call-argument
    /// replacement; a read in the emitted header counts as every arm.
    /// Includes terminator operands (and thus carried edge arguments), but
    /// excludes hoisted header work and the cursor's skipped instruction.
    /// An unknown-step cursor edge reads the run to form the next address.
    /// Pin prelude stores keep their canonical values live separately: only
    /// an arm that hands the pin to a callee counts as a reader here.
    fn arms_reading(
        &self,
        plan: &DispatchLoop,
        invariant: &LoopInvariants,
        cursor: Option<&Cursor>,
    ) -> HashMap<IrValueId, usize> {
        let canonical = |value: IrValueId| invariant.replaced.get(&value).copied().unwrap_or(value);
        let pins: HashMap<IrValueId, IrValueId> = invariant.pins.iter().copied().collect();
        let mut blocks_reading = vec![HashSet::new(); self.function.blocks().len()];
        for (index, block) in self.function.blocks().iter().enumerate() {
            let header = index == plan.header.index();
            if !header && !plan.region[index] {
                continue;
            }
            let reads = &mut blocks_reading[index];
            for (position, instruction) in block.instructions().iter().enumerate() {
                if header
                    && (invariant.hoisted.contains(&position)
                        || cursor.is_some_and(|cursor| cursor.instruction == position))
                {
                    continue;
                }
                if let IrInstruction::Define { result, .. } = instruction
                    && let Some(replacement) = invariant.replaced.get(result)
                {
                    // emit_part_instruction emits only an alias of the
                    // canonical projection, or nothing for its definition.
                    if replacement != result {
                        reads.insert(*replacement);
                    }
                    continue;
                }
                reads.extend(instruction.operands().into_iter().map(canonical));
                if let IrInstruction::Define {
                    operation: crate::IrOperation::Call { arguments, .. },
                    ..
                } = instruction
                {
                    reads.extend(arguments.iter().filter_map(|argument| {
                        invariant
                            .pin_arguments
                            .get(argument)
                            .and_then(|parameter| pins.get(parameter))
                            .copied()
                    }));
                }
            }
            reads.extend(block.terminator().operands().into_iter().map(canonical));
            if let Some(cursor) = cursor
                && let IrTerminator::Jump {
                    target, arguments, ..
                } = block.terminator()
                && *target == plan.header
                && self.function.blocks()[plan.header.index()]
                    .parameters()
                    .iter()
                    .zip(arguments)
                    .any(|((parameter, _), argument)| {
                        *parameter == cursor.index && !cursor.steps.contains_key(argument)
                    })
            {
                reads.insert(canonical(cursor.run));
            }
        }
        let mut readers = HashMap::new();
        for (_, blocks) in &plan.arms {
            let reads: HashSet<IrValueId> = blocks_reading
                .iter()
                .enumerate()
                .filter(|(index, _)| blocks[*index])
                .flat_map(|(_, reads)| reads.iter().copied())
                .collect();
            for value in reads {
                *readers.entry(value).or_default() += 1;
            }
        }
        for value in &blocks_reading[plan.header.index()] {
            readers.insert(*value, plan.arms.len());
        }
        readers
    }

    fn set_part(&mut self, part: Part) {
        if let Some(dispatch) = &mut self.dispatch {
            dispatch.part = part;
        }
    }
}

/// Whether the contents of the frame slot `key`, which the enclosing
/// function does not use, never cross a transfer between the parts: the
/// enclosing function's call of the dispatch function, a part's guaranteed
/// tail call of it or of an arm, and a part's return
/// (compiler/match-dispatch-lowering). Such a slot is the own allocation of
/// each part that uses it.
fn confined(key: FunctionSlot, across: &BTreeSet<usize>) -> bool {
    match key {
        // A planned value's allocation crosses when a value it holds does;
        // `across` holds the allocations the storage plan finds.
        FunctionSlot::OwnedValue(slot) => !across.contains(&slot),
        // Written and read within one edge or one instruction, which one
        // part emits.
        FunctionSlot::EdgeSnapshot(_)
        | FunctionSlot::TransferScratch
        | FunctionSlot::ArrayFillIndex(_) => true,
        // Reached through the address, reference or range its instruction
        // forms. An address derived from that one, such as a field's
        // address or a range view, is a register value a part may pass to
        // the next in its tail call, and the storage plan follows values,
        // not addresses, so the slot counts as crossing.
        FunctionSlot::Address(_)
        | FunctionSlot::IndexedDirectory(_)
        | FunctionSlot::IndexedReference(..) => false,
        // Written by the enclosing function before the loop and read by the
        // parts.
        FunctionSlot::Spill(_) => false,
        // Never in a split frame: a waiting call's result occurs only in a
        // function that waits [WAIT-1] and a context's result only in one
        // that starts a bound context [WAIT-3], and a function with either
        // is emitted whole (the `waits` and context-prelude reasons that
        // keep a loop unsplit); the result slot
        // occurs only in a register-returned definition's public entry,
        // which holds no loop.
        FunctionSlot::WaitingResult(_) | FunctionSlot::ContextResult(_) | FunctionSlot::Result => {
            false
        }
    }
}

/// The part-local slot holding the kept box of a pinned reference, which the
/// part hands to callees in its place.
fn pin_slot_name(parameter: IrValueId) -> String {
    format!("%wf.pin.{}", parameter.ordinal())
}
