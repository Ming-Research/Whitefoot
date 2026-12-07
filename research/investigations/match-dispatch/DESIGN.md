# Interpreter dispatch through `match`

Whitefoot has no function values and no dynamic dispatch; runtime dispatch
over a closed set is `match` [FN-5]. A bytecode interpreter written in
Whitefoot is therefore a loop around a `match`:

```wf
fn run(vm: &mut Vm, code: &Array<Cell>, frame: &mut Array<u64>) -> u64 {
  let mut pc: u32 = 0;
  loop {
    match code[pc] {
      Add(d, a, b) => { frame[d] = frame[a] + frame[b]; pc = pc + 1; }
      BrIf(c, t)   => { if frame[c] != 0 { pc = t; } else { pc = pc + 1; } }
      Ret(r)       => { return frame[r]; }
    }
  }
}
```

The writer writes this loop and no tail calls; the compiler produces the
tail calls. Stages 2 and 3 below measured interpreters whose arms each end
in a `musttail` self call instead. That spelling was taken to reach the
compiler as the same loop without a check, and the work no longer uses it:
[Stage 4](#stage-4-loop--match-) makes `loop { match }` itself compile to
tail calls.

The question is how the compiler lowers such a loop, and whether a Whitefoot
interpreter compiled that way can match or exceed Silverfir-nano's
interpreter, whose dispatch chain is generated assembly. The consumers are
Halo, the Lua 5.1 engine for firn ([Halo investigation, G4 and
E2/E3](../halo/DESIGN.md)), and a Whitefoot wasm 2.0 interpreter running
CoreMark against Silverfir-nano on the same module.

## What the compiler emits today

One LLVM function. The loop header loads the tag and switches on it; every
arm branches back to the header:

```llvm
header:
  %tag = load i32, ptr %cell
  switch i32 %tag, label %invalid.tag [ i32 0, label %Add  i32 1, label %BrIf ... ]
invalid.tag:
  unreachable          ; was `call void @abort()` before this branch
Add:
  ...
  br label %header
```

Whether LLVM duplicates the dispatch into each arm (threaded code) or keeps
one shared indirect branch is its choice, and register allocation runs over
the whole function, so the state the arms share (pc, frame base, memory base
and length) competes with every arm's temporaries.

The abort default cost a range comparison and branch before the jump table on
every dispatch; it is now `unreachable` (compiler/backend-facts).

## Proposed lowering

Each arm becomes its own function. Every value live at the loop header
becomes a parameter, so it travels in a register from handler to handler, and
each arm ends with its own dispatch:

```llvm
define i64 @run(ptr %vm, ptr %code, ptr %frame) {
  %spill = alloca %run.spill                 ; state beyond the register budget
  %r = call i64 @run.dispatch(ptr %vm, ptr %code, ptr %frame, i32 0, ptr %spill)
  ret i64 %r
}

define i64 @run.Add(ptr %vm, ptr %code, ptr %frame, i32 %pc, ptr %spill) {
  ; the arm's body
  %pc1 = add i32 %pc, 1
  %tag = load <cell[pc1].tag>
  %h   = load ptr, <@run.handlers[tag]>
  %r   = musttail call i64 %h(ptr %vm, ptr %code, ptr %frame, i32 %pc1, ptr %spill)
  ret i64 %r
}
```

An arm that returns delivers its value as an ordinary return; `musttail`
carries it back to `run`'s caller without a frame per dispatched instruction.

- **State beyond the registers** (owner direction, 2026-10-04). A handler
  takes K register parameters plus one pointer to a spill block allocated in
  `run`'s own stack frame. K comes from the target's argument registers under
  the convention used: the default C convention gives 8 on arm64, 6 on
  x86-64 System V and 4 on Windows x64, and `preserve_none`, where LLVM
  offers it, raises K and removes callee-saved register saves from handlers.
  The stack rather than a global, because Halo re-enters `run` for nested
  Lua calls and several contexts may run interpreters at once. Which values
  get registers follows Silverfir-nano's finding that a register pays where
  it breaks a binding loop-carried dependency chain, not where references
  are most numerous.
- **Tag to handler** (open; measured in E0). A: the tag stays dense and the
  dispatch loads `handlers[tag]`, two dependent loads per dispatch. B: the
  tag's value is the handler's offset from a base, one load per dispatch, as
  Silverfir-nano stores the handler address in each cell; every other
  `match` on that enum then sees sparse tags and loses its dense jump table,
  and the tag widens to 32 bits.
- **Inside an arm.** A non-tail call is an ordinary call; the state in
  registers is saved around it, so it belongs in cold arms or is inlined.
  Owned bindings of the arm are released before the transfer, as [FN-10]
  already places releases. A loop in a waiting function, lowered as a
  coroutine frame, is outside the first version.

## Evidence carried over from Silverfir-nano

Silverfir-nano's interpreter decisions and measurements are in that
repository's `mcts_mem/silverfir/interpreter.md` and its `interpreter/`
subtree (read at commit `42396c9d`). The findings this work depends on,
all measured on Apple M-series unless stated:

- Removing one dispatch is worth about one cycle, removing one instruction
  from every handler 0.03 to 0.09 cycles, so dispatch count dominates; that
  is the bytecode designer's lever (folding moves and constants into
  operands, fused compare and branch), not the compiler's.
- A dispatch is bound by load latency: about four memory operations each,
  mostly loads of the instruction stream. Loading a taken branch's target
  handler at handler entry, off the critical path, was worth 4.8% of
  CoreMark cycles.
- One accumulator register for a value consumed by the next instruction was
  worth 29%; the first register-resident local 15 to 16%, the second about
  4% on CoreMark.
- A predictable indirect branch and a bounds check against a length already
  in a register cost nothing measurable.
- The indirect-branch predictor memorises a dispatch sequence up to about
  256 to 320 dispatches and degrades sharply beyond; replicating handlers
  does not recover it.
- Handler placement alone moves results by up to about 20%, through address
  bits at and above the page that address-space randomization changes per
  launch; a single launch measures which way that draw fell, not the code.

## E0: lowering shapes in C

Before the compiler changes, E0 measures what the candidate shapes reach when
LLVM compiles them, using one small interpreter written in C. The handler
semantics are written once and compiled into each variant, so the variants
differ only in dispatch and state carriage.

- **Interpreter.** A register machine with fixed 16-byte cells (opcode,
  three 16-bit operands, a 32-bit immediate) and about twenty opcodes:
  moves, integer and float arithmetic, fused compare-and-branch, jumps,
  bounds-checked 32-bit memory loads and stores, call and return over a
  frame stack.
- **Kernels.** A tight counting loop (few handlers, predictable), recursive
  Fibonacci (call and return), a sieve (memory), Mandelbrot (float), and a
  generated loop body of more than 1,024 dispatches with shuffled opcodes
  (beyond the predictor's memorisation).
- **Variants.** (1) `switch` in a loop; (2) computed goto; (3) `musttail`
  handlers with table lookup (A) under the default convention; (4) the same
  under `preserve_none`; (5) `musttail` with the handler offset in the cell
  (B). Each also in three operand-access forms: checked against the frame
  length, `u8` operands with 256 slots of frame headroom (no check, accepted
  by today's checker per the Halo witnesses), and unchecked.
- **Measurement.** Cycles and instructions retired per process from
  `/usr/bin/time -l`, divided by the dispatch count from a separate counting
  build. Fixed work per kernel. Each binary is launched at least ten times,
  variants interleaved, and the median taken. A null comparison of one
  variant against itself with unreachable padding inserted before its code
  gives the noise floor.

Criteria, fixed before any measurement:

- **Shape selection.** The compiler's target shape is the variant with the
  lowest geometric mean of median cycles per dispatch over the five kernels.
  One variant beats another only when the difference exceeds the larger of
  2% and the null comparison's spread.
- **Falsifier of the proposed lowering.** If variant 3 or 4 does not beat
  variant 1 under that rule, E0 does not justify per-arm functions, and the
  direction returns to the owner before any compiler change.
- **Tag to handler.** B goes to a decision card only if it beats A by at
  least 3% on the geometric mean and loses more than 2% on no kernel.
- **Calling convention.** The gap between variants 3 and 4 prices the
  targets without `preserve_none`; it is reported, not used to select.
- **Operand checks.** The differences between checked, `u8` and unchecked
  access are reported to the Halo investigation for G4; they select nothing
  here.

## E0 outcome

Measured on an M1 Pro ([results](../../experiments/match-dispatch/RESULTS.md)):

- Per-arm functions under `preserve_none` are 15% (checked) and 21% (`u8`)
  below the switch loop, so the proposed lowering stands; computed goto in
  one function does not reach it once the checked form's state is live.
- Passing more state than the convention's argument registers costs 8% with
  one parameter over and 43% with two, which makes the spill block a
  requirement of the lowering, not a refinement.
- Option B stays open: it misses the recorded 3% on the five-kernel test,
  but the dispatch-floor kernel added afterwards shows a 20% reduction of
  dispatch cost once no frame round trip hides it. It is re-measured in the
  wasm interpreter, which has an accumulator and register-resident locals.
- For Halo's G4: frame-index checks cost 4.0% over `u8` operands, the fetch
  comparison 2.3%, and the index representation itself 9.0% over pointers;
  the last is a candidate compiler improvement (carrying a derived address
  instead of a loop-carried index), to be designed separately.

The same work run on Silverfir-nano's interpreter on the same core
([comparison](../../experiments/match-dispatch/RESULTS.md#the-same-work-on-silverfir-nanos-interpreter))
costs about 2.0 to 2.25 cycles per dispatch against E0's 3.6 to 4.5, with
dispatch counts within 20%: the best `u8` variant takes 1.5 to 2.3 times
Silverfir-nano's cycles. E0's interpreter keeps every value in frame memory;
Silverfir-nano keeps an accumulator and its hottest locals in registers. The
dispatch shape is the smaller lever; reaching Silverfir-nano needs the
interpreter's hot values carried as loop state, which the per-arm lowering
keeps in registers.

## E1 outcome

E1 adds Silverfir-nano's accumulator and two pinned locals to E0's
interpreter ([results](../../experiments/match-dispatch/RESULTS.md#e1-silverfir-nanos-register-residency-in-the-same-interpreter)):

- With both, the unchecked C form reaches 1.16-1.37x of Silverfir-nano's
  cycles on the same work, and the WF-expressible `u8` form 1.26-1.79x.
- Passing the handler base along the chain brings the unchecked form's
  instruction count to Silverfir-nano's on `loop` while its cycles stay 1.37x;
  the residue is the dispatch's latency structure (a writeback load of the
  next cell, no early load of the next handler), which LLVM chooses.
- Three consequences for the lowering. The handler base travels as a hidden
  parameter rather than being rematerialised per handler. A loop-carried
  index whose every use addresses one array (`code[pc]`, `regs[base + a]`)
  is the largest remaining cost of the expressible form, 10-30% over
  pointers, so carrying the derived address beside or instead of the index
  is the next lowering candidate. And the accumulator and pinned locals are
  the interpreter writer's loop-carried values, which the per-arm lowering
  keeps in registers only if the register budget admits them.

## Stage 2: the lowering in the compiler

Implemented as compiler/match-dispatch-lowering in
`compiler/src/backend/emitter/dispatch.rs`. The recogniser takes the first
block, in block order, that ends in a `match` over a nominal enum with at
least two targets taking no parameters, whose loop is entered only through
it and left only by returning or jumping back to it. The emitter keeps the
blocks before the loop in the enclosing function, whose entry into the
header becomes a call of the dispatch function and a return of its
result; it then emits the dispatch function (the header, always inlined,
ending in a table transfer) and one function per arm, whose edges back to
the header become guaranteed tail calls of the dispatch function. All parts
share one parameter list under `preserve_none`; the enclosing function's
frame is passed by pointer, and a slot only one part uses becomes that
part's own allocation.

Measured on the WF port of E0's interpreter
([results](../../experiments/match-dispatch/RESULTS.md#stage-2-the-whitefoot-interpreter-under-the-compilers-lowering)):
10-17% fewer cycles than the same compiler emitting the loop whole on three
kernels and 6% on the fourth, and 1.11-1.35x of the C `u8` form.

The parts use `preserve_none` where a build-time probe finds it (LLVM 19 and
later) and the C convention otherwise. Past the convention's argument
registers the values the loop cannot change wait in the frame; a loop that
still does not fit is emitted whole. The enclosing function computes the
loop's invariant loads once and passes the handler table's address where a
register is left. `whitefootc --dispatch-ledger` reports each loop's
verdict. Derived addresses for loop-carried indices remain open as status
board item `coord-wfbl-06-02`.

## Later stages

1. Done as stage 2: the lowering with its register budget; values the loop
   cannot change move to the frame past the registers, and invariant loads
   are hoisted into the enclosing function.
2. Done as stage 2: the Whitefoot interpreter measured under both
   emissions against E0's C forms.
3. Stage 3, below: a wasm interpreter in Whitefoot running CoreMark against
   Silverfir-nano on the same module.

## Stage 3: a wasm interpreter running CoreMark

The question is how far a wasm interpreter written in Whitefoot, compiled
by the stage-2 lowering, is from Silverfir-nano's interpreter on the same
CoreMark module, and which part of the gap belongs to the interpreter's
design and which to the compiler. wasmi, a tail-calling interpreter in
plain Rust with a register-form bytecode, scores close to Silverfir-nano,
so a tail-calling interpreter needs no generated assembly to come near it.

The module is Silverfir-nano's `benchmarks/wasi/coremark/coremark.wasm`
(49,968 bytes, 92 functions, 118 distinct opcodes counting the `0xfc`
prefixes separately: integer and float arithmetic, sign extension,
saturating truncation, `memory.copy` and `memory.fill`), importing eight
WASI functions: `args_get`, `args_sizes_get`, `clock_time_get`,
`fd_close`, `fd_fdstat_get`, `fd_seek`, `fd_write` and `proc_exit`.

The interpreter is built in two steps:

- **v1, a direct stack machine.** The loader decodes the module's sections;
  a translator rewrites each function body into one array of a Whitefoot
  `enum` of operations with branch targets, stack heights and callee
  indices resolved; the value stack and the locals share one array of
  `u64`, the stack pointer and frame base travel as loop-carried state, and
  linear memory is an array of bytes. A host call leaves the interpreter
  function and returns to a driver that performs it, since a waiting
  function is not split [compiler/match-dispatch-lowering's provisional
  exclusions]. The interpreter implements the opcodes the module uses and
  the loader rejects any other; safety comes from Whitefoot's checks on
  every access, not from a wasm validator, so a malformed module reaches an
  error, never undefined behavior.
- **v2, measured steps toward the fast designs.** Each step is one
  mechanism from Silverfir-nano (an accumulator for the top of the stack,
  locals resident in registers, folded operations) or wasmi (register-form
  operations), measured alone so its effect is attributed.

Measurement: on the M1 Pro, Silverfir-nano's interpreter
(`sf-nano-cli --interp`) and the Whitefoot interpreter run the same module
with the same arguments, alternating launches, and each side's score is the
median of the launches' CoreMark scores.

Criteria, fixed before the first measurement:

- **Correctness.** A run counts only when CoreMark reports correct
  operation: every CRC it validates matches.
- **v1 position.** v1's score is reported as a ratio to Silverfir-nano's;
  there is no threshold. The prediction, written before measuring, is
  0.3-0.5x, a stack machine executing every `local.get` and `local.set`
  as an operation.
- **A v2 step** is kept when it raises the median score by at least 2%
  over the previous step, twice the 1% the E0 null comparison measured as
  layout noise; each step records its predicted effect before it is
  measured.
- **Compiler attribution.** A gap that profiles to code the compiler emits
  around a handler (reloads, spills, checks it could have proved) rather
  than to the interpreter's design goes on the status board as a compiler
  item in the owning session's area, with the profile as evidence.

## Stage 3 v1 outcome

v1 runs the module correctly (every CRC CoreMark validates matches) and
scores 0.223x Silverfir-nano's interpreter, below the predicted 0.3-0.5x
([results](../../experiments/match-dispatch/RESULTS.md#v1-the-direct-stack-machine)).
At 3.94 cycles and 18.2 instructions per dispatch, the per-dispatch cost is
already near E0's tail-call forms; the gap is the dispatch count, one per
wasm operation including every local access and constant, and the
instructions each handler spends on operand-stack checks and frame traffic.
The v2 steps therefore start with the mechanisms that remove dispatches:
locals and constants folded into operands (Silverfir-nano's `MovSlot` and
`MovConst` and its folded arithmetic, or wasmi's register form), then an
accumulator for the top of the stack.

Writing v1 also found that checking one function grows faster than its size
(`docs/todo.md`, "Checking one function grows faster than its size"): the
interpreter function checks only with each handler's body in a function of
its own.

## Stage 3 v2 so far

Register-form operations on frame slots (v2a), constants in frame slots
(v2b), fused compare-and-branch operations (v2c), the stack box kept across
helper calls (v2d), handler bodies written into their arms (v2e), fewer
copies (v2f), address additions folded into loads and stores (v2g) and an
accumulator register (v2h) bring the interpreter to 0.519x of
Silverfir-nano, 2971.8 against 5730.7 in one run
([results](../../experiments/match-dispatch/RESULTS.md#v2h-an-accumulator-register)).
Each step since v2b removed dispatches or instructions per dispatch; at
about 4.2 cycles for each of 506 million dispatches the remaining cost is
still both the number of dispatches and each handler's instructions
beyond its operation, among them the next cell's address recomputed from
its index on every dispatch (`docs/todo.md`, "Interpreter dispatch
lowering"). Like Silverfir-nano's translator, v2h passes a value from the
operation that computes it to the next one, its single consumer, in an
accumulator register instead of a frame slot, for 135 million of the 506
million dispatches. The checker's growth with function size still limits
the interpreter's form: a handler that delivers a value from a `match`
stays a helper function.

## Stage 3 on x86-64

Every stage-3 result so far is from the M1 Pro, where the convention without
callee-saved registers, `preserve_none`, passes 24 integer arguments in
registers. On x86-64 it passes 12
([argument registers](../../experiments/match-dispatch/RESULTS.md#argument-registers)),
and the C convention passes 6. v2h's split loop takes 16. Below that budget,
compiler/match-dispatch-lowering moves the values the loop cannot change into
frame slots, and emits the loop whole when the parts still do not fit. The
convention is chosen by a build-time probe of `/usr/bin/clang`, and LLVM 19
added `preserve_none`. So the form depends on the host's clang:

- the 14900K runner has clang 18 and so builds parts under the C convention;
- an x86-64 host with clang 19 or later uses `preserve_none`.

The question: how does the lowering emit v2h on x86-64 under each
convention, and how far is the interpreter from Silverfir-nano's on the same
x86-64 host?

**Method.**
- **Interpreter:** v2h as `wasm/gen.py` writes it at the measured revision,
  compiled by that revision's `whitefootc`.
- **Emission:** `--dispatch-ledger` reports whether the dispatch loop split
  and otherwise the first condition it failed.
- **Workload:** the CoreMark 2K performance run, `0x0 0x0 0x66 2000`.
- **Comparison:** Silverfir-nano at `5f248e44`, release `sf-nano-cli
  --interp`, alternating launches with `wasm/coremark.py`, medians.
- **Hosts:**
  - the 14900K, with its clang 18, for timing;
  - a GitHub-hosted `ubuntu-24.04` runner with clang 19 as `/usr/bin/clang`,
    for the `preserve_none` emission. Its timing indicates only, since the
    runner's processor is not chosen.

**Prediction, written before measuring.**
- **Clang 18 (C convention):** the loop does not fit the 6 registers even
  with the values it cannot change in the frame, so it is emitted whole,
  and the ratio to Silverfir-nano falls well below the M1's 0.519.
- **Clang 19 (`preserve_none`):** the loop splits with some values in the
  frame. The ratio stays near the M1's, 0.40 to 0.52.

**What decides the next step.** The rule is fixed now.
- **Split with `preserve_none` and ratio at least 0.45:** x86-64 needs
  nothing of its own beyond a clang that has the convention. The next
  lowering change is the loop-carried index carried as an address
  (`docs/todo.md`, "A loop-carried index is recomputed into an address in
  every arm").
- **Not split under `preserve_none`, or ratio below 0.45 with the parts
  reading frame slots on the hot path:** the next change is the x86-64
  register budget, meaning which values the parts carry in registers.
- **Clang 18 only:** the C convention's result is recorded as the cost of a
  host without the convention. Whether the 14900K gets a clang with it goes
  to the owner, because the runner is shared with other repositories.

## Stage 3 on x86-64 outcome

**The first `preserve_none` build failed.** With clang 19, the lowering
split v2h's loop into parts taking all 12 integer registers it counted for
x86-64. The build then failed in register allocation: the parts' transfer,
a guaranteed tail call through a table-loaded address, needs one of those
registers for the address. `regprobe.py` now measures that transfer itself.
It gives 11 on x86-64 Linux, 12 on Windows x64 and 24 on AArch64, under
clang 19 and 20
([argument registers](../../experiments/match-dispatch/RESULTS.md#argument-registers)).
The budget is corrected to those counts.

**After the correction, the loop splits under both conventions**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-on-x86-64)):
- `preserve_none` on a hosted EPYC: 11 registers and 4 values in the frame,
  0.771 of Silverfir-nano. This is indicative only, since the processor is
  not chosen.
- The C convention on the 14900K under clang 18: 6 registers and 9 values in
  the frame, 0.560 of Silverfir-nano.

The measured interpreter splits on both hosts, and each ratio clears the
threshold the rule set. These runs compare Whitefoot with Silverfir-nano on
different processors and toolchains. They do not isolate what the split, or
either convention, costs on x86-64, and the M1's 0.519 was measured on
another processor.

By the rule fixed before measuring, the loop splits under `preserve_none`
with a ratio of at least 0.45. So the next lowering change is the
loop-carried index carried as an address. The 14900K's clang 18 has no
`preserve_none`, so timing that form there needs a newer clang on the host,
which the runner's other users share.

## Stage 3: the code cursor

Every dispatch of v2h computes its next operation's address from an index.
An arm computes `next = pc + 1` or a branch target, tests `next < n`, and
transfers. The header then addresses `code^.inner[pc]`, the hoisted
`Slots<Op>` payload plus `pc` times the `Op` stride, before it loads the
tag. E1 put the C interpreter's index form 1.1 to 1.3 times above its
pointer form with every other mechanism equal, almost all of it computing
`code[pc]` and `regs[base + a]` from indices
([E1](../../experiments/match-dispatch/RESULTS.md#e1-silverfir-nanos-register-residency-in-the-same-interpreter)).
The frame half, `regs[base + a]`, was measured in the compiler and refused
(compiler/match-dispatch-lowering, derived frame-slot addresses: +0.9%).
This section takes the other half.

**Question.** How many of each dispatch's instructions go to turning `pc`
into the next operation's address and checking it? Which way of carrying
the address instead would remove them, on x86-64 and AArch64?

**Candidates.**
- **Cursor beside the index.** The parts carry `&code^.inner[pc]` in
  addition to `pc`, and the arms advance both. It costs one more argument
  register, which on x86-64 is one of 11.
- **Cursor instead of the index.** The parts carry only the address. The
  rare uses of `pc` itself recover it as the cursor's distance from the
  payload divided by the stride: a trap's report, a call's return address,
  a branch's relative target. The bounds test becomes an end-pointer
  comparison.
- **A power-of-two `Op` stride.** Padding `Op` lets an index become an
  address in one shifted add. This interacts with the enum tag width
  (`docs/todo.md`, "An enum's tag is an `i32` whatever its variant count").
- **None.** If the attribution below finds few instructions, the index stays.

**First step: attribution, no compiler change.** Compile v2h at main with
the gate's pinned LLVM on x86-64 (`preserve_none`), and with macOS's clang
on AArch64. Disassemble the hot arms: `I32Add`, `I32AddA`, `I32AddAD`,
`LocalGet`-shaped copies, `BrIf` and the compare-and-branch fusions. Count
each arm's instructions by role: the operation, operand and result slots,
the next operation's address, the bounds test, and the transfer.

**Rule for the next step, fixed now.**
- **Average at least 2 instructions per hot arm** on the address and the
  bounds test: build the cursor-instead-of-index candidate in an
  experiment branch. Judge it by CoreMark against its base under the
  stage-3 criterion: adopt if the median score rises at least 2%.
- **Fewer:** record the attribution and close this candidate.

**Attribution**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-the-code-cursor)).
Every hot arm ends in the same dispatch steps, in an order of its own.
Forming the next operation's address and testing it takes 7
of the 21 instructions `I32Add` executes on x86-64: the next index, a
compare and a branch, then a move, a shift and two additions that turn the
index into an address. On AArch64 it takes 4 of 19, the shift folding into
one addition. Both exceed the rule's 2, so the next step is the
cursor-instead-of-index candidate.

Three findings bear on how to build it:
- **The arms already hold the cursor.** Each arm receives the matched
  element's address, the header value it reads the operation's fields
  through. The dispatch forms the next element's address again from the
  next index, not from that address. On v2h a cursor beside the index
  would therefore cost no register; the cursor instead of the index also
  frees the index's register.
- **`Op` is already 16 bytes.** A power-of-two stride is in place, and
  x86-64 addressing scales an index by at most 8, so the shift stays.
  That candidate is closed.
- **x86-64 forms what a free register would hold.** With the index's
  register freed, the handler table's address could become a parameter
  again: every x86-64 arm forms it with `leaq table(%rip)`. Every arm that
  reads a frame slot also reloads the stack's payload pointer from the
  enclosing frame. On AArch64 both stay in registers.

**Building the candidate.** The arms already hold the address, so the
candidate is built and measured in two steps.
- **A, the cursor beside the index.** The lowering recognises a header that
  addresses the matched element by a carried index into a run of slots
  whose address the loop cannot change, when the arms read the element
  through that address. The parts carry the address in the parameter that
  held it as a header value, so the parameter list is unchanged. Entering
  the loop, the enclosing function forms the address from the entry's
  index. An edge back to the header moves the address the arm received by
  `next - pc` elements, which the host folds to one addition when
  `next = pc + 1`. The header uses the address it receives. The moved
  address is exactly the element's: the edge passes `next` to a header
  whose indexing of it was proved, so `next` lies inside the run.
- **B, the cursor instead of the index.** A, and the index is no part's
  parameter. A part that reads it recovers it as the address's distance
  from the run's first element divided by the element's size. A
  comparison of `pc + 1` with the run's length becomes a comparison of
  the moved address with the run's end address, which the enclosing
  function computes once and the parts receive. Only a step of one
  element is compared that way: `pc` is below the length, so the moved
  address is at most the end address, and no address outside the run and
  its end is formed.

**Predictions**, from the attribution's `I32Add` path, before measuring:
- **A:** 3 fewer instructions per sequential arm on x86-64, where the
  move, the shift and two additions become one addition, and 1 fewer on
  AArch64, where the shifted addition and the tag's load become one
  pre-indexed load. Branch arms keep about their counts.
- **B:** 2 fewer again per sequential arm on both, the index's increment
  and move. A branch arm whose next index joins `pc + 1` and a target pays
  2 or 3 instructions to recover `pc`.

**Criterion, fixed before measuring.**
- **Correctness.** Every launch reports CoreMark's CRCs, and the gate
  passes.
- **Measurement.** CoreMark 2K, the branch's compiler against its merge
  base's on v2h, 7 alternating launches, medians.
- **Host.** The 14900K decides, with the gate's pinned LLVM and
  `preserve_none`. Its `/usr/bin/clang` stays at 18 until the downstream
  projects pin a release built with the pinned major. Until then, the
  14900K under clang 18, the hosted x86-64 runner and macos-15 (AArch64)
  are indications only.
- **Adoption.** A is adopted if its median is at least 2% above the
  base's. B's further changes are adopted if B's median is at least 2%
  above A's. If A falls short and B is at least 2% above the base, B is
  adopted whole.

**Outcome**
([results](../../experiments/match-dispatch/RESULTS.md#a-and-b-on-the-14900k)).
On the 14900K with the pinned LLVM, A raised the median score 13.0% over
the base, above it in all 7 pairs, so A is adopted. A repeat with a twin
of the base gave 13.3%, with the twin within 1% of the base. B scored 1.6% below A,
below it in all 7 pairs, so its further changes are refused. B fell short
for three reasons:
- B's sequential arms saved one instruction, not the predicted two: the
  moved address still passes through a move into its carried register.
- Its branch arms recover `pc` on every dispatch.
- The end address took the index's register, so no register was freed
  for the handler table's address.

The hosted runners agree that A gains and disagree on B, within their
spreads. B's implementation stays on the branch
`claude/stage3-cursor-instead`.

## Stage 3: x86-64 register pressure

With the code cursor, x86-64's `I32Add` runs 18 instructions. Two kinds of
them exist because the parts have more values than registers. Every arm
that reads a frame slot first reloads a value kept in the enclosing frame
(`addq 0xc8(%r11)`). Every arm also forms the handler table's address
(`leaq table(%rip)`), since no register is left to pass it. The split keeps
4 values in the frame, choosing first those that the fewest arms read,
regardless of how often those arms run (compiler/match-dispatch-lowering).

**Question.** Which values are kept in the frame? Which of them do the hot
arms read on every dispatch? Would keeping a different set in registers
remove those reloads, or leave a register for the table's address?

**First step: attribution, no compiler change.** Emit v2h's module on
x86-64 with the gate's pinned LLVM at this branch. From it:
- list the parts' parameters and the values kept in the frame, with the
  number of arms that read each;
- identify the value the hot arms reload;
- count the hot arms' instructions spent on reloads and on forming the
  table's address.

**Rule for the next step, fixed now.**
- **The hot arms reload a kept value on every dispatch:** build a
  candidate that changes which values the frame keeps. Judge it by CoreMark
  on the 14900K against its base, with a twin of the base as the noise
  control, and adopt it if the median rises at least 2%.
- **Otherwise:** record the attribution and close this step.

**Attribution**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-x86-64-register-pressure)).
The hot arms reload a kept value on every dispatch: the stack's element
address, which 129 of the 318 arms read. Meanwhile three values that at
most two arms read hold registers. So the rule's first branch applies.
Both causes are defects of the general lowering, not of this program:
- **Reads through replaced projections are not counted.** The spill order
  counts the arms that name a value, while an arm reaches a box the loop
  keeps through its own projection, which emission replaces by the hoisted
  one.
- **An unread address stays a parameter.** With the code cursor, the run's
  address remains a part parameter although no part reads it.

**The candidate.** Count an arm as reading a value when it reads any
projection that emission replaces by that value, or hands such a value to
a callee through a part's pin slot. Leave out of the parts' parameters a
hoisted value that no instruction emitted in a part reads.

**Prediction:** on x86-64 the stack's element address moves to a
register, removing the reload from every arm that reads a frame slot. The
register freed by the code's element address keeps one more value out of
the frame, or passes the handler table's address.

**Criterion, fixed before measuring**, extended by the owner's direction
that this lowering serves Lua and other interpreters, not this one:
- **Measurement on two interpreters, the 14900K deciding:**
  - the stage-3 wasm interpreter on CoreMark 2K;
  - Halo's Lua interpreter on its `fib` and `loop` kernels, built from
    Halo-wf at a commit pinned to a release built with LLVM 22.
- **Each comparison:** the branch's compiler against its base, with a
  twin of the base, 7 interleaved launches, medians.
- **Adoption:** if CoreMark's median rises at least 2% and no Halo kernel
  falls more than 2%.
- **The code cursor itself** is measured on the same Halo kernels against
  its own base, as a check that it serves another interpreter.

**Outcome**
([results](../../experiments/match-dispatch/RESULTS.md#the-register-pressure-candidate-and-the-code-cursor-on-halo)).
- **The candidate is not adopted under the rule.** CoreMark rose 1.3% on
  the 14900K, short of 2%. No Halo kernel moved.
- **The code cursor slows Halo.** Halo's `loop` is 5.7% slower with the
  cursor, in every pair, and its `fib` about 1% slower, in 6 of 7 pairs,
  against a twin within 0.2%. The cursor, adopted on the wasm interpreter
  alone, does not serve Halo as built.

**Edges by their step.** An edge back to the header moves the received
address only where its index is the received index moved by a constant,
`pc + k`, which the host folds to one addition. Every other edge forms the
element's address from the run, as the header did before the cursor. The
parts then keep the run's address wherever an arm has such an edge.

**Prediction:**
- **Halo:** its edges take their index from helpers, so they form the
  address from the run as before the cursor, and its times return to the
  pre-cursor ones.
- **The wasm interpreter:** its sequential arms keep the moved address,
  and its branch arms form theirs from the run, one subtraction fewer
  than with the cursor. CoreMark stays at the cursor's score.

**Criterion, fixed before measuring**, on the 14900K against a twin, 7
interleaved launches:
- **Adopted** if neither Halo kernel is more than 1% slower than before
  the cursor (`e1708490c`), and CoreMark is no more than 2% below the
  cursor's score (`3a260446c`).
- **Otherwise** the cursor's adoption is reopened.

**Outcome**
([results](../../experiments/match-dispatch/RESULTS.md#edges-by-their-step)).
Edges by their step meet the criterion:
- **Halo:** `loop` matches its time before the cursor (1.000) and `fib`
  is within 0.5% (1.005, slower in every pair, within the 1% allowed).
- **CoreMark:** 2.4% above the cursor, above it in every pair, against a
  twin at 1.000.

So the cursor stays, with this rule for its edges. The measured branch
also carries the register-pressure candidate. Alone, that candidate gave
1.3% against its 2% rule; in this branch the two together give the 2.4%.
It is kept as a correction rather than adopted as a gain: the recorded
spill order spills the values the fewest arms read first, and the
implementation had missed reads through projections and pins.

## Stage 3: the gap to Silverfir-nano

The stage-3 wasm interpreter is the yardstick for this lowering because its
ceiling is known. Silverfir-nano's interpreter is close to the best this
dispatch shape reaches, and wasmi, a Rust interpreter dispatching by tail
calls, is reported at about 80% of it. A Whitefoot interpreter compiled
from the same design should reach that too. Halo's Lua interpreter remains
the check that a change does not cost another interpreter. Where Halo
cannot reach the wasm interpreter's shape, the gap points at Halo's
implementation, as its next index taken from helpers does.

**Question.** On the 14900K with the pinned LLVM, how far is v2h, compiled
by main, from Silverfir-nano on CoreMark, and from wasmi where it runs the
same module? Where do the remaining instructions per dispatch go?

**First step: the ratio, no compiler change.** Run v2h compiled by main,
a twin of it, Silverfir-nano `5f248e44` (`sf-nano-cli --interp`) and
wasmi's command-line runner where it installs. Use CoreMark 2K with 7
interleaved launches and medians. Then compare the hot arms' machine code
with Silverfir-nano's handlers, role by role, as the code cursor's
attribution did.

**Use of the result.** The ratio sets how much room is left. The
attribution orders the next lowering candidates by the instructions they
would remove from the hot arms. Each candidate keeps its own rule, written
before it is measured: the wasm interpreter on the 14900K decides, and
Halo must not regress.

**Outcome of the measurement**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-the-gap-to-silverfir-nano)).
On the 14900K, v2h scores 0.692 of Silverfir-nano and wasmi 0.848. v2h
makes the fewest dispatches of the three. The whole gap is in each
dispatch: v2h's `I32Add` runs 17 instructions on x86-64 where wasmi's
corresponding handler runs 6. At wasmi's cost per dispatch, v2h would
score about 0.97 of Silverfir-nano. So the room left is about 1.4 times,
all of it in the code each dispatch runs.

## Stage 3: binding what wasmi and Silverfir-nano bind

The owner set closing this gap as the evidence that the lowering is at
its best. Even a straight copy of wasmi's design should score about like
wasmi. The means are to bind values to registers across handlers as
wasmi and Silverfir-nano do. Their contracts, against v2h's parts:

| value | wasmi | Silverfir-nano, x86-64 | v2h on x86-64 |
|---|---|---|---|
| next operation | cell pointer, the cell holding its handler's address | cell pointer, handler address in the cell, next handler word preloaded | element address and index; tag, then a handler table |
| frame | stack pointer (an address) | frame base register | frame index plus the stack's element address |
| linear memory | base and length in registers | base and length in registers | element address in a register, length read from memory at each access |
| accumulators | integer and two float registers | integer and float accumulators, two locals of each kind | the integer `acc` |
| bound of the next operation | none (validated code) | none | `pc + 1 < n` at every dispatch |

Each row v2h lacks is a lowering mechanism, since the language has no
pointers or code addresses. The order follows the instructions each would
remove from the hot arms. Each one is a candidate with its own rule:
- **1. The handler's address in the element.** A split dispatch loop's
  matched element carries its arm's address, so the dispatch loads the
  next handler from the element it moves to, instead of a tag and then a
  table entry. This saves about two instructions and a dependent load per
  dispatch. Its first step measures the upper bound with a prototype, not
  the final representation. The representation (where the address lives,
  who writes it, and an enum matched by several loops) is designed only if
  the bound clears the rule.
- **2. The frame as an address.** The frame index used as the base of
  slot accesses travels as the address of its first slot, as the code
  cursor carries the matched element. This saves a base computation per
  slot-reading arm, and one register.
- **3. The memory's length in a register.** A run's length that the loop
  reads on every access, and changes only in some arms, travels in a
  register those arms update.
- **4. The index, once registers allow.** Revisited after 1 to 3.

The bound of the next operation is a language question, whether the
proof can show the code cannot fall off its end. It is outside these
lowering steps.

**Criterion for each candidate, fixed before it is measured.** CoreMark 2K
on the 14900K with the pinned LLVM, against its base with a twin, 7
interleaved launches. Adopted if the median rises at least 2%, and neither
of Halo's `fib` and `loop` kernels is more than 2% slower. The goal is
wasmi's 0.848 of Silverfir-nano, then Silverfir-nano itself.

**Outcome of candidate 1**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-the-handlers-address-in-the-element)).
The prototype scores 1.101 of its base on the 14900K, ahead in all 7
launch pairs, and its `I32Add` runs 15 instructions instead of 17. The
bound clears the rule, so the representation is designed next.

Halo's `fib` and `loop` stay within 0.5% of the base. Halo's interpreter
did not receive the word, though, so that result checks nothing about the
mechanism itself. The language's layout ceilings
([OP-9](../../../spec/kernel-spec.md)) bound each stored enum by its
product layout, alignment included. Halo's `Cell` has only `u8` and `u32`
fields, so its alignment ceiling is 4, and an 8-byte-aligned word cannot
enter it.

**The representation's open choices.**
- **Where the word lives:**
  - in every value of the enum, as in the prototype;
  - or only in the enum's run storage, where the stride grows and values
    elsewhere keep their size.
- **Who writes it:** every construction in the first case, every store
  into a run in the second.
- **Its width and alignment:**
  - an address at pointer alignment, which only an enum whose ceiling is
    8-byte aligned admits;
  - an address at the ceiling's alignment, which Halo's `Cell` admits at
    20 bytes instead of 12;
  - a 32-bit offset from a base, 16 bytes for `Cell`, at the cost of
    adding the base at each dispatch.
- **An enum matched by several split loops:** which loop's arms the word
  names.
- **Fragment builds:** a construction in one fragment names an arm in
  another, so arms cannot stay internal to their module.

**Next experiment: the word in a 4-byte-aligned `Cell`.** The question is
whether the word helps an interpreter like Halo's, whose cells are small
and 4-byte aligned. The prototype places the 8-byte address at the enum's
ceiling alignment where that is below 8, loading and storing it with that
alignment. Base, prototype, twin, and Halo's `fib` and `loop` on the
14900K, 7 interleaved launches.
- **For the representation:** if either kernel gains at least 2% and
  neither loses more than 2%, the representation must cover such enums,
  and the address and offset forms are compared next.
- **Otherwise:** this form gives a Lua-like interpreter nothing, and the
  card says so.
- **CoreMark:** must stay within its twin's spread, since `Op` is already
  8-byte aligned.

**Outcome of the word in a 4-byte-aligned `Cell`**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-the-handlers-address-in-the-element)).
Against candidates 1 and 2 alone, Halo's `fib` takes 2.3% less time and
`loop` 1.8%, while the twin stays within 0.2%. That clears the criterion,
so the representation must cover enums whose ceiling is below pointer
alignment. Comparing the address with a 32-bit offset remains open.

CoreMark is unchanged, as `Op` is already 8-byte aligned. With this
commit (`8a93bbb90`) it scores 5970.1, 1.099 of main, the same as
candidates 1 and 2 alone
([run 37579981158](https://github.com/Ming-Research/Whitefoot/actions/runs/37579981158)).

**Outcome of candidate 2**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-the-frame-as-an-address)).
- **The mechanism works:** the frame base leaves every slot access.
- **The time does not move:** CoreMark scores 0.994 of candidate 1 alone on
  the 14900K, below the rule.
- **Halo is not covered:** its interpreter reaches frame slots only inside
  helpers, so it does not receive the mechanism.

The candidate is not adopted.

## Stage 3: where the time goes

Candidate 1 removed one dependent load from the dispatch chain and gained
10%. Candidate 2 removed a cheap instruction from every slot access and
gained nothing. So counting instructions does not rank the remaining
candidates. The owner asked for an attribution of the whole gap before more
candidates. wasmi is the reference, because it is compiled by LLVM from
Rust: whatever wasmi's code achieves, a Whitefoot interpreter's code should
reach.

**Question.** Of the cycles v2h spends beyond wasmi, which part is due to
each of the following?
- the lowering of `match` to tail calls;
- the language's proof obligations, such as the test of the next index
  against the code's length;
- the interpreter's own design: which values live in frame slots and which
  in registers, and how calls build frames.

**Method.**
- **Counterfactual time, not instruction counts.** Remove one cost and
  measure cycles or score: the bounds tests by rewriting them to true in
  the emitted LLVM, separate dispatch per branch outcome, and each
  candidate.
- **Cycles per comparable handler.** For v2h and wasmi, from sampled time
  shares, per-handler counts and total cycles on the M5.
- **Machines.** The M5 has hardware counters; the 14900K remains the
  yardstick.

**Outcome**
([results](../../experiments/match-dispatch/RESULTS.md#stage-3-where-v2hs-time-goes-against-wasmi)).
- **The measured dispatch counterfactuals leave most of the gap.**
  - On the M5, candidates 1 and 2 with the bounds tests removed save 2.4%
    of cycles. v2h still spends 3.61 cycles per dispatch, against wasmi's
    2.32.
  - Separate dispatch per branch outcome saves nothing.
- **The bounds tests no longer cost time.**
  - On the 14900K they cost 3.7% on main but nothing once candidate 1
    shortens the dispatch chain.
  - On the M5 they never cost anything.
  - A language mechanism that removes them would not be justified by
    performance on this interpreter.
- **On the M5, the per-execution costs of `I32AddD` and of calls differ
  most from wasmi's, and their extra instructions reflect the interpreter's
  frame and accumulator design.** These are per-execution costs, not a
  weighted share of the total gap.
  - A value read from a frame slot that the operation before it has just
    written: `I32AddD` takes 4.7 cycles where `I32AddAD`, reading the
    accumulator, takes 1.85.
  - Calls take 28 cycles against wasmi's 15.6.
  - wasmi's translator keeps more values in its integer register (`ireg`).
    v2h's accumulator holds a value only when the next operation is its
    one consumer.

**Next step, awaiting the owner.** Adopt wasmi's choices in v2h's
translator: keep the values wasmi keeps in registers in loop parameters,
and build call frames as wasmi does. Then compare with wasmi again. That
changes the interpreter, not the compiler.
- **If v2h then comes within a few percent of wasmi:** the lowering is at
  its best for this interpreter shape.
- **If it does not:** the remaining difference is again attributed by
  counterfactuals.

Two constraints carry into the design:
- on x86-64, v2h's split loop already takes all 11 integer argument
  registers of `preserve_none`;
- on x86-64, wasmi's handlers take 7 integer arguments under `sysv64`, of
  which only 6 can travel in registers.

## Stage 4: `loop { match }`

An interpreter is written as a loop around a `match`, with no tail calls in
its source. The compiler's back end turns that loop into one function per
arm with guaranteed tail calls between them. Every measurement so far used
interpreters written with a `musttail` self call ending each arm, so
whether `loop { match }` reaches the split lowering at all is untested.

**Known obstacles, each to be fixed rather than avoided:**
- **[INV-1] at a join.** An invariant over loop variables that different
  arms update is lost where their paths join before the back edge
  (`docs/todo.md`, "A loop invariant is lost where a guarded update joins
  an untouched path").
- **Check time.** Checking one large function grows faster than its size
  (`docs/todo.md`, "Checking one function grows faster than its size").
  This applies to any interpreter written as one function.
- **One back edge.** A `match` inside a loop reaches the back edge through
  one join after the `match`. Each arm needs its own transfer, so the
  lowering must give each arm the dispatch that follows that join.

**First step: what the compiler does today.** Rewrite two interpreters as
`loop { match }`: the four-instruction interpreter of the dispatch tests,
and v2h, with `gen.py` writing the loop form. Record, for each:
- the checker's verdict, and every refusal's rule and witness;
- the dispatch ledger's verdict for the loop, and its reason if it is not
  split;
- for a split loop, the emitted parts against the `musttail` spelling's.

This changes no compiler. Each obstacle found then gets its own design,
and a change to a language rule goes to the owner first. After that,
v2h's gap to Silverfir-nano and wasmi is measured again in the loop form.

**Outcome of the first step.** The compiler was built from `8a93bbb90` on
the owner's M5. Two interpreters were written as `loop { match }`:
- the four-instruction test interpreter, by hand;
- v2h, by a one-off rewrite of `gen.py`'s output. It turns each arm's
  `return musttail run(..., pc: X, fp: F, acc: A)` into assignments, and
  moves the statements that followed a failed guard into its `else`.

The findings, in the order they block:

1. **The back end already splits `loop { match }`.** The test interpreter
   checks, splits into 4 arm functions and runs correctly. The arms fall
   off the `match` to one back edge, and each still ends in its own
   guaranteed tail call.
2. **In a loop, a call that writes a box blocks a bound derived from the
   box's length.** After such a call, even one whose `ensures` preserves
   the length, `fp + 4 <= stack^.inner.len` still holds. It re-proves the
   invariant at the back edge and admits `stack^.inner[fp]`. But
   `4 <= stack^.inner.len`, which drops the non-negative `fp`, is no longer
   derived. In v2h the frame contract is the loop invariant
   `fp + 65536 <= stack^.inner.len`, so after a helper writes a frame slot
   `stack^.inner.len - 65536` is refused [OP-2]. Minimal witness, compiler
   `8a93bbb90`:

   ```wf
   fn touch(stack: &Box<Array<u64>>) -> r: unit writes(stack.inner) contract {
     ensures stack^.inner.len == entry(stack)^.inner.len;
   } {
     if 0_u64 < stack^.inner.len {
       set stack^.inner[0_u64] = 1_u64;
     }
     return unit;
   }

   fn walk(stack: &Box<Array<u64>>, fp0: u64, k: u64) -> r: u64 writes(stack.inner) contract {
     requires fp0 + 4_u64 <= stack^.inner.len;
   } {
     let fp = fp0;
     loop (
       invariant fb: fp + 4_u64 <= stack^.inner.len
     ) {
       touch(stack: stack);
       let room = stack^.inner.len - 4_u64;
       set stack^.inner[fp] = room;
       if room == 7_u64 {
         return room;
       }
     }
     return 0_u64;
   }
   ```

   | variant | verdict |
   |---|---|
   | the witness, with the call | refused [OP-2] on `room` |
   | the call under `if k != 0_u64` | refused [OP-2] on `room` |
   | no call | accepted |
   | the same fact as a `requires` of a loop-free function, then the call | accepted |
   | the fact `4 <= stack^.inner.len` from an `if` guard, then the call | accepted |
   | the fact `fp + 4 <= stack^.inner.len` from an `if` guard without a loop, then the call | accepted |
   | the invariant `4 <= stack^.inner.len`, then the call | accepted |
   | the call, then only the back edge and `stack^.inner[fp]`, no `room` | accepted |
   | `fp` an immutable parameter instead of a loop variable | refused [OP-2] on `room` |

   The refusal needs a loop, a call writing the box, and a bound that drops
   a term of the invariant. Every arm of v2h that writes a frame slot
   through a helper meets it.

   **Cause: the checker falls short of the specification.** After the
   call, closed L0 holds `L = D`, where `D` is the call's datum for the
   length. The loop header's affine theorem gives `fp - D <= -4` through
   `D`'s image. [MSR-4]'s step 6, the affine-left / L0-right bridge,
   combines the two into `4 <= L`.

   The checker never takes that step for this bound. It builds the lower
   target of a subtraction's integer domain without its right-hand term
   (`right: None`, `compiler/src/semantic/entailment/flow/prover.rs`, in
   the subtraction's normalization), and `numeric_affine_proof` returns
   before the bridge when that term is absent.

   The fix is in the checker: submit each finite component with its
   right-hand term through the complete numeric disposition. No rule
   changes.
3. **[INV-1] at a join.** An arm that updates a loop variable under a guard
   (`set fp = nf` after `nf + 4 <= len`), beside arms that leave it alone,
   fails the invariant `fp + 4 <= len` at the back edge, even when the other
   arms do nothing else. Without the update it is accepted. This is the
   join of `docs/todo.md`'s INV-1 entry, and every interpreter whose calls
   and returns change a frame base meets it.
4. **Check time grows with the cube of a join's width.**

   | arms | `loop { match }` | `musttail` spelling | no loop, one join after the `match` | the same, one `set` per arm |
   |---:|---:|---:|---:|---:|
   | 40 | 0.11 s | 0.04 s | 0.05 s | — |
   | 80 | 0.51 s | 0.07 s | 0.26 s | 0.03 s |
   | 160 | 3.59 s | 0.14 s | 1.84 s | 0.20 s |
   | 320 | 35.0 s | 0.33 s | 18.7 s | 1.53 s |
   | 640 | — | — | — | 15.3 s |

   - **The source:** the join of the `match`'s arms, in loops or not. A
     `match` whose every arm returns has no such join.
   - **Even the barest arms grow so:** an arm that only sets one variable
     to a constant still grows about tenfold per doubling.
   - **Where the time goes in v2h's loop spelling:** the entailment state's
     `DerivationLedger::intern` and `join_at_once`.
5. **No `continue`.** An arm that leaves early for the next operation must
   nest everything after that point in an `else`. The `musttail` spelling
   used `return musttail` as a `continue` carrying new values.
6. **The cursor's step through the join after the `match`.** Each arm's new
   `pc` reaches the back edge through one join after the `match`. The step
   analysis sees that join's value, not the arm's own `pc + 1`, so each arm
   forms the cursor from the run (`madd` on AArch64) instead of stepping
   it. The fix is in the back end: read each arm's own incoming value at
   that join.

A floating loop variable travels in a floating register of the split: the
four-instruction interpreter with an `f64` accumulator reports "9 integer
and 1 floating" registers and runs correctly.

Findings 2 to 5 concern the checker and the language; finding 6 is a
lowering fix. Each one's design and the plan follow from the analyses of
the checker, the language and the back end.

## Stage 4: the gaps and the plan

The goal is that an interpreter written as `loop { match }` compiles to the
shape wasmi's and Silverfir-nano's handlers have and runs about as fast,
with every gap closed in the language or the compiler and none routed
around.

The inventory comes from three analyses run on the owner's instruction,
of the checker, the language and the back end. They used the compiler
built from `8a93bbb90`, wasmi 2.0.0's source and AArch64 code, and
Silverfir-nano's generated AArch64 handlers (`5f248e44`). Each witness in
[`witnesses/`](witnesses/) was rechecked with that compiler and has the
verdict listed below. Each is promoted into a compiler or conformance test
by the change that fixes it.

### The checker

**C1. A bound the specification derives, after a box-writing call in a
loop.** A checker defect: [MSR-4]'s step 6 is skipped for a subtraction's
lower bound, as finding 2 above details. The fix routes every finite
integer-domain component, with its right-hand term, through the complete
numeric disposition, across all operations rather than a subtraction
special case. No rule changes.
- `bound-after-call.wf`: refused [OP-2].
- `bound-no-call.wf`, `bound-requires.wf`: accepted.

**C2. A join loses a relation the writer stated as a loop invariant.**
Every input of the join proves the relation, but the joined state does
not hold it. Under [ENT-5]'s join, which takes the arms' exits, and
[ENT-6], which gives differing values a fresh image, this is what the
specification prescribes. It takes four forms:

| form | refused | accepted control |
|---|---|---|
| a scalar updated under a guard in one arm, untouched in another | `join-min.wf`, [INV-1] | `join-only-set.wf`, `join-only-keep.wf` |
| a box length after a call made in only one arm | `helper-min.wf`, [INV-1] | `helper-all.wf` |
| the relation needed after the join, before the back edge | `helper-post-use.wf`, [OP-4] | — |
| two variables updated together | `correlated-cache.wf`, [INV-1] | `correlated-one.wf` |

A ten-operation interpreter with calls, returns, memory and a frame
contract meets it (`rich.wf`; `rich-no-helper.wf` passes). So does v2h.

Proving the invariant on each edge into the back edge's join covers only
the first and second forms. The proposed rule (Q137) keeps the ordinary
join and transports the loop header's written relations across it:
- for each active header relation whose operands are live there, check it
  on every input with the existing disposition;
- where every input proves it, publish it over the joined values;
- at the back edge, prove the next header batch on each incoming edge.

This adds automatic facts, so [ENT-5], [ENT-6] and [INV-1] change. Its
cost is a fixed number of existing queries per relation and per input, not
an enumeration of paths.

**C3. Check time grows with the cube of a join's width** (finding 4).
- **Cause:** the checker joins every continuing exit at once, and the join
  builds every pair of the union of the inputs' rows, with a parent list
  over all inputs (`entailment/state.rs`): O(arms × rows²).
- **The specification:** it fixes the join's result, not this
  construction.
- **Fix, investigated first (Q140):** after C2's per-edge back-edge proof,
  build a join only where something reads it, and make the join exact but
  demanded, memoizing pairs.
- **Target, fixed before measuring:** linear growth in arms at fixed arm
  size, no more than 2.5 times per doubling. The 320-arm synthetic loop
  takes 35 s today.

### The language

**L1. No `continue`** (`continue.wf`, [FORM-1]; [GRAM-6] excludes it).
The proposal (Q138) is `continue;` and `continue @label;` with the current
values of the loop variables:
- it adds a back edge carrying [INV-1]'s and [RANGE-3]'s obligations;
- releases follow [STOR-3]'s edge rule;
- a counted loop takes its increment;
- [GIVE-1] counts it only as an escape from an enclosing initializer.

A value-carrying transfer is refused: plain assignment already lowers to
the edge's values.

**L2. Code validated once cannot be used.**
- **What exists:** a translator can prove `forall j: targets[j] < n`
  (`validate-targets.wf` accepted).
- **What is missing:** the executor cannot instantiate that fact where it
  reads a target ([RANGE-4], `range-use.wf`), and a range fact cannot name
  an enum payload's field ([RANGE-1], `range-payload.wf`).
- **The proposal (Q139):**
  - an explicit `use R(i)` of an active range clause inside a local
    invariant;
  - read provenance tying the value read to the version of the run it was
    read from;
  - range facts over a guarded variant's integer fields;
  - a source-order proof-event model, so that range and affine proofs
    compose without cycles.
- **Prior decision:** `design/language/checks-and-proofs/range-facts.md`
  refused exactly these, preferring guards. The proposal reopens it on a
  new consumer, immutable translated code.
- **Measured value:** none in time (the bounds counterfactual). The value
  is that a validated program needs no per-dispatch test and that a
  translator error is caught.

**L3. A validator returning `unit` cannot state its guarantee.**
`validate-targets-unit.wf` is refused [FN-9], while the same validator
returning a count is accepted. The proposal, part of Q139: a success route
selects a range postcondition whatever the payload's type, the payload
supplying only the terms it has.

**L4. Operations a complete wasm interpreter needs.** These go on demand,
not in this plan: a saturating float-to-integer conversion, and a 128-bit
vector type.

**What needs no language change:**
- The interpreter's state in registers is its loop variables, `f32` and
  `f64` included.
- Register, slot and immediate operand forms and superinstructions are
  ordinary variants.
- Dispatch through handler addresses stays a lowering.

### The back end

**B1. The cursor's step through the join after the `match`** (finding 6).
While emitting each arm, read the header's argument through the
predecessors that arm reaches:
- an equal step through a join keeps the step;
- mixed steps take a pointer phi of each predecessor's cursor;
- arbitrary targets form the cursor from the run.

#### Mixed-join cursor transport: question, comparison and rejection criterion

**Question.** Does carrying the matched element's address through a join
between a constant-step index and an absolute target remove useful work
beyond the current constant-step/rebase lowering? The reported static census
on main identifies 33 mixed sites among 41 rebasing continuing edges out of
359 in v2h; this is an opportunity count, not a dynamic cost measurement.
The candidate preserves both the numeric index and its corresponding cursor.
A constant-step predecessor advances the received cursor, an absolute-target
predecessor forms its cursor from the stable run, and a pointer phi merges
them. Equal constant steps through a join retain one step; joins containing
only arbitrary targets retain run-based rebasing.

**Scope and safety.** Implement this one candidate in dispatch lowering,
without opcode-specific cases, new acceptance rules or runtime checks.
Preserve bounds guards, target-domain obligations, stable storage and the
index/address correspondence. In particular, a loaded target must not cause
an `inbounds` address to be formed before its bound is established on that
path. Where a guard follows the scalar join, address transport must preserve
its dominance over address formation. The selected implementation approach
distributes a compare-only bounds guard to the incoming paths, preserving
one execution of the original comparison on each path, and joins the
pointers only after success. Failure retains the original continuation;
the former joined guard is removed. Merely omitting `inbounds` is
insufficient for an arbitrary loaded index: [STOR-6] still requires exact
target-index and scaled-offset representation. Joins whose guard or failure
continuation cannot be transported safely keep the existing rebase.
Unknown steps still rebase; this candidate does not compute `next - old`.

**Comparison.** Generate identical v2h source once from this revision's
`research/experiments/match-dispatch/wasm/gen.py`. Compile it with main at
`032a0f665`, the candidate, and an independently built twin of that main.
Use the same LLVM, optimization settings and CoreMark 2K workload. Also
compile Halo-wf at `641eb29f48334489ff62af3b3ed71721c2967fb6`
with all three compilers and full LTO; run `fib` at N = 35 and `loop`.
This source supplies the current cancellation arguments, watch lifetime,
canonical float spellings and Boolean equality forms. Its benchmark graph
and both kernel sources are byte-identical to `acb39ad7f`, used in
[the previous Halo comparison](../../experiments/match-dispatch/RESULTS.md#the-register-pressure-candidate-and-the-code-cursor-on-halo).
The interpreter has also evolved, so the comparison qualifies B1 against
current main on identical current source; its absolute times do not repeat
the historical measurement. CI must confirm this pinned source's acceptance
by all three compilers before timing.
The temporary CI workflow is manually dispatched to keep research inputs
outside automatic correctness workflows. It first offers a two-round hosted
smoke run; the measurement is seven interleaved launches in rotated order on
the 14900K.
Record correctness, per-round results, medians, spread, paired
candidate/main and twin/main ratios, and dispatch ledgers. Inspect affected
address sequences and any added branches or spills before attributing a
score change to eliminated fall-through rebasing. Hosted results qualify
the workflow, not the performance claim.

**Prediction and rejection criterion, fixed before measuring.** Mixed-join
transport should remove fall-through rebasing at recognized mixed sites
while retaining necessary absolute-target rebasing. Adopt only if v2h
CoreMark's median score rises at least 2%, neither Halo kernel (`fib`,
`loop`) becomes more than 2% slower, and the result is distinguishable from
the twin. Reject or leave inconclusive a result that misses these conditions.
Incorrect pointer formation, changed acceptance or an added runtime check
fails regardless of performance. A lower GEP count alone is not adoption
evidence; extra spills or branches count against the measured result.

**Prior objections.** The
[per-arm derived-pointer trial](../../experiments/match-dispatch/RESULTS.md#frame-slots-addressed-from-a-derived-pointer)
cut v2h instructions 3.3% but raised score only 0.9%, below its criterion.
The [carried-frame prototype](../../experiments/match-dispatch/RESULTS.md#stage-3-the-frame-as-an-address)
scored 0.994 of its comparator and missed Halo's non-inlined helpers; its
AArch64 `Copy` reconstructed the stack base. B1 changes join transport,
not frame-slot consumers, and makes no claim to address either failure.
Replacing the index with the cursor scored 1.6% below carrying both, so B1
retains numeric PC, including its trap, outcome and saved-return uses.
Moving every cursor by `next - old` slowed Halo `loop` 5.7%; B1 preserves
the [constant-step/rebase rule](../../experiments/match-dispatch/RESULTS.md#edges-by-their-step)
that removed that regression. Absolute target bounds authorize valid
address formation, not cheaper relative arithmetic.

**Uncertainties.** The census supplies neither dynamic fall-through
frequency nor optimized x86 cost. Bounds established after a join constrain
where address formation may assert validity. The candidate must account for
the run as a reader wherever a transported alternative rebases. Halo timing
is a regression control, not evidence that helper-based frame accesses
receive this mechanism.

**Expected coverage.** The generated v2h source contains 33 mixed sites:
`BrIf`, `BrUnless`, `BrIfMove`, ten ordinary `BrI32` compares, eighteen
accumulator `BrI32` compares, and `BrIfC`/`BrUnlessC`. The last bounds guard
at each site qualifies the selected index before transfer. `BrIfMove` also
forwards unchanged values through nested joins; recognizing those values by
their common SSA source preserves its failure path's original PC. The
candidate ledger must expose the transported count, including zero; 33 is
the expected coverage to verify in CI, not an observed compiler result.

**Later candidates.** Persistent frame pointers require complete consumer
rewriting, helper coverage and an explicit usable relation for `enter`'s
successful frame result; stable length alone does not supply that relation.
Producer-supplied target addresses require a separate private representation
and lifetime design; carrying a pointer alone does not remove its first GEP.

**Result on the 14900K.** Whitefoot run 38196645988 (candidate 22071cccd,
main `032a0f665` and its twin, seven rotated rounds, CoreMark 20000
iterations, Halo-wf `641eb29f4` with full LTO). The candidate ledger shows
33 transported mixed joins in v2h, as expected, and 0 in every Halo loop.

| Workload | Candidate/main, paired median (range) | Twin/main, paired median (range) |
| --- | --- | --- |
| v2h CoreMark score | 1.0128 (1.0095-1.0154), higher in 7/7 | 1.0011 (0.9979-1.0024) |
| Halo `fib` time | 1.0008 (0.9952-1.0036) | 1.0033 (0.9940-1.0130) |
| Halo `loop` time | 0.9998 (0.9965-1.0035) | 1.0013 (0.9984-1.0083) |

The CoreMark gain is consistent and separated from the twin, and neither
Halo kernel slowed, but 1.3% misses the pre-registered 2% adoption
threshold, so by that criterion the candidate is not adopted. The owner
then ruled to keep it as an exception (board card lm-b1-adopt, option B),
under the standing rule that a change which reads as an ordinary
optimization, adds little complexity and is not a hack may stay for a small
stable gain. The threshold above is unchanged as the record of what was
predicted; the adoption rests on the owner's ruling, not on meeting it.

**B2. Parameters that only travel.** `natural-loop.wf` passes its
`count0` and the enclosing frame through every arm unread. The fix is
liveness over real observations, applied to the dispatcher, the arms and
the entering call before the registers are counted.

**B3. The handler word's representation (Q135).**
- **Placement:** a compiler-private pointer word in every value of a
  selected enum, aligned at most to the enum's ceiling.
- **Several loops:** one word per dispatch family that fits the ceiling;
  an enum with more families than fit keeps the tag and the table.
- **Fragments:** a composition-wide layout plan, with hidden cross-fragment
  symbols.
- **Writers:** constructors write it, copies keep it, and replacing a whole
  value rewrites it.
- **Measured alternatives:** a 32-bit offset.

**B4. Interpreter state and register pressure (Q141).**
- **What fails today:** a loop whose changing values exceed the registers
  is not split at all (`loop-pressure.wf`: 37 integer registers needed,
  24 available). The spill order counts reading arms, not frequency, and
  only unchanging values spill.
- **The plan:** B2's liveness first. Then memory base and length carried
  as values that effects refresh. Then cold changing values kept in the
  enclosing frame, with spill choice weighted by frequency.

**B5. Frame-relative addressing has to rewrite uses.** On AArch64 the
frame-cursor prototype's `Copy` rebuilds the stack base
(`sub x8, x1, x23, lsl #3`) and adds the index back. Candidate 2 is not
adopted; reopen it only with a changed mechanism.

**B6. Load the next handler early**, within each arm, where its address
is valid and the code cannot change before the transfer.

**B7. Calls and returns.** Separate the interpreter's choices (copying
constants into every frame, the metadata's width) from lowering:
- carry the callee frame's address from the caller's;
- keep dead state out of helper calls;
- weigh an inline zero fill against the call to the C library.

Matching wasmi's call cost is worth about 2% of cycles.

**B8. Tag width and payload packing (Q142).**
- **Tag:** sized by the variant count, with fields packed under the
  ceilings.
- **Gain:** Halo's `Cell` shrinks from 12 bytes to 8.
- **Measurement:** alone, then with B3.

**B9. Bounds tests.** Guest memory tests stay. Code-validity tests go
only with L2's proof.

**B10. Split eligibility.**
- **Current scope:** only a function's first dispatch loop splits, and
  waiting functions, overlap groups and synthesized functions are emitted
  whole.
- **Plan:** widen this as natural witnesses require.

### The interpreter's own design (Q143)

wasmi's handlers keep values in registers and use immediates where v2h
reads frame slots, and its calls copy no constants. On the M5 those are
where v2h's remaining cycles go. They are expressible in WF today, so the
parity program changes v2h's translator to make the same choices. Any
form WF then refuses or compiles poorly becomes a gap above. Compiler and
interpreter changes are measured separately.

### Decided so far

The owner decided on 2026-10-07 and 2026-10-08:
- **Approved:** Q135 (A: a handler word only in enums a split loop
  matches, the layout plan a lowering input), Q137 (option B), Q138 (A),
  Q139 (A, all three parts), Q140, Q141 (A, with the register classes
  below), Q142 (A), Q143 (A) and Q145 (A with A2: a read instantiates range
  facts).
- **Moved earlier:** range facts used per element in ordinary proofs (Q139's
  first part and Q145 A2) leave phase 5 and follow the checker-completion
  change, owned by the checker-facts line.
- **Open:** Q144, the fork grain.

**R1. A run-time test the checker can decide is a redundant source form
(Q145).** An `if` whose condition the automatic derivation proves, or
refutes, at that point is rejected with a repair, as a redundant proof
block already is. It sweeps from programs the tests their proofs make dead,
and its yield grows with C2's and L2's facts. `docs/todo.md` holds the
entry.

**Closure evaluation.** Beyond C3's join, the owner proposed computing the
closure backward from each obligation within the closure space, instead
of closing every program point forward:
- a bound is a shortest path in a point's difference-bound graph;
- at a join it is the weakest of the predecessors' answers, memoized.

The results stay those [ENT-4] and [ENT-5] fix, with no SMT. Q140's
counters decide between demanded joins and this broader evaluation;
`docs/todo.md`'s check-time entry holds the criteria.

### Plan

| phase | work | decisions | exit |
|---|---|---|---|
| 1. The natural form checks | C1; C2's rule and per-edge back-edge proof; C3's demanded joins and the closure evaluation below; L1; R1 | Q137, Q138, Q140, Q145 | v2h written by `gen.py` as `loop { match }` checks in seconds, splits and runs CoreMark correctly. The `musttail` spelling leaves `gen.py` and the dispatch tests. |
| 2. Lowering on the natural form | B1, B2, B3, B4 | Q135, Q141 | The natural form reproduces the handler word's 1.10 on the 14900K, and Halo is not slower. |
| 3. The interpreter's design | v2h takes wasmi's register, immediate and call choices | Q143 | Each refusal it meets is a gap above. |
| 4. Layout and scheduling | B8, B6, B7 | Q142 | Each step under the measurement rule. |
| 5. Validated code | L2, L3, and R1's reading of range facts at a read if chosen | Q139, Q145 A2 | The executor carries no per-dispatch code test. |
| 6. The residual | attribute what remains against wasmi, then nano, per handler | — | Parity or an explained limit. |

The measurement rule throughout: CoreMark on the 14900K gains at least
2% per step, and Halo's `fib` and `loop` are not more than 2% slower.
Halo's interpreter, in Halo-wf, also uses the `musttail` spelling; its
move to `loop { match }` follows phase 1.

### Phase 1 outcome

Observed on [PR #270](https://github.com/Ming-Research/Whitefoot/pull/270)
at 8e33ca298, on an Apple M5:

- **The exit is reached.** v2h generated by `gen.py` as `loop { match }`
  checks in 7.6 s, splits into 318 arm functions, and runs CoreMark to the
  final CRC wasmi and Silverfir-nano produce (0x4983). Before C2 it was
  refused after 12.0 s at `let room = stack^.inner.len - 65536_u64;`.
- **Done:** C1 (two defects: the finite components used L0 only, and a
  measure operand had no term), L1, C2 with Q146 option A pending the
  owner, the dispatch tests written as `loop { match }`.
- **Part of B2 fell out of the tests' move.** Lowering hands every binding
  in scope to each join, so values the loop never reads counted as read and
  were carried. With joins read only through read parameters, the test
  interpreter takes 8 integer registers as its `musttail` spelling did, not
  11, and v2h takes 16 instead of 19.
- **R1 is not in #270.** Deciding by any one origin can reject a test whose
  deletion breaks a later proof
  ([witness](https://github.com/Ming-Research/Whitefoot/blob/claude/natural-loop-r1/research/investigations/redundant-tests/origin-publication.wf)),
  so the rule now decides only when every fact the branch would establish
  is derivable. It still rejects a decided test in 133 conformance cases
  and 15 programs. The migration waits for Q147, Q150, Q151 and Q152 on
  branch `claude/natural-loop-r1`.
- **C3 is not done.** One `set` per arm checks in 0.24 s, 1.55 s and 15.1 s
  at 160, 320 and 640 arms, as before: C2 removed only the joins that served
  induction.
- **Found:** a disequality with a constant does not tighten a bound (Q148);
  the old checker accepted a false counted next-slot invariant, which
  ENT-2(j) now refuses.

## Phase 2: lowering on the natural form

### Baseline

Observed on the 14900K with the gate's pinned LLVM, at main `1a6a96c5b`
plus only the temporary run on `claude/natural-lowering`
([run 37769271380](https://github.com/Ming-Research/Whitefoot/actions/runs/37769271380)):
CoreMark 2000 iterations, 7 interleaved launches per engine, every final
CRC 0x4983.

| engine | median score | of nano | spread |
|---|---:|---:|---:|
| v2h, `loop { match }` | 5449.6 | 0.698 | 0.8% |
| its twin | 5449.6 | 0.698 | 1.6% |
| v2h, the earlier `musttail` spelling (`gen.py` at `3142e15c6`) | 5405.4 | 0.692 | 1.4% |
| wasmi 2.0.0 | 6622.5 | 0.848 | 1.7% |
| Silverfir-nano `5f248e44` | 7812.5 | 1.000 | 0.8% |

Both spellings were compiled by the same compiler. The natural form now
splits as the `musttail` spelling did, into 318 arms over all 11 integer
argument registers with 4 unchanging values in the frame, and scores the
same within the spread. So phase 2 starts from the earlier attribution
([where the time goes](#stage-3-where-the-time-goes)) unchanged: the gap to
wasmi is 0.698 to 0.848. Compiling and checking take 23 s for the natural
form and 6.3 s for the `musttail` spelling on that host.

### The register classes (B4, Q141)

The owner directed B4 to start from what wasmi and Silverfir-nano keep in
registers, and to find general features a compiler can recognize in any
`loop { match }`, not wasm-specific ones; without such features their
register binding is out of reach. Read from wasmi 2.0.0's tail-call
handler signature and Silverfir-nano's x86-64 and AArch64 generators (source
only, nothing run):

| class | wasmi | Silverfir-nano | feature in a `loop { match }` |
|---|---|---|---|
| dispatch state | `ip`; the next handler, from the cell | `pc`; the next handler word, preloaded | the matched sequence's cursor `seq[i]`, `i` loop-carried |
| loop state few arms change | `sp`, the frame base; `instance`, changed at cross-instance calls | `frame`; `code_base`, changed at calls and returns | a loop-carried value most arms read and only some arms write |
| storage shape | `mem0`, `mem0_len`, refreshed after growth and host calls | `mem_base`, `mem_len`, refreshed on chain re-entry | a base or length of storage that only effects on that storage change |
| hot data | `ireg`, `freg32`, `freg64` | the accumulators and two pinned locals, chosen by its linker from the bytecode | the interpreter writer's own loop variables |
| invariant context | `store` | the entry state pointer | a value the loop never changes |

Owner's ruling: the compiler recognizes the dispatch state, loop state few
arms change, storage shape and invariant context by these features; hot
data is the interpreter's design, written as loop variables, which get
registers first; when values exceed the registers, values on the
loop-carried dependency chain keep their registers before invariant ones,
instead of ranking by frequency. The source reading widened the second
class from frame bases to any loop state few arms change, because wasmi's
instance pointer and nano's code base share the frame base's feature.

### Next: the handler word (B3, Q135 A)

Candidate 1's prototype gave 1.101 on the 14900K in the `musttail`
spelling; reproducing it on the natural form is the phase's exit. The
representation follows Q135 A: a compiler-private word in every value of
an enum that a split dispatch loop matches, written by its constructors,
kept by copies and rewritten by whole-value replacement, aligned at most to
the enum's ceiling so a 4-byte-aligned `Cell` admits it.

**Criterion, fixed before measuring.** CoreMark 2K on the 14900K against
main with a twin, 7 interleaved launches: adopted if the natural form's
median rises at least 2% and neither of Halo's `fib` and `loop`, once Halo
is written as `loop { match }`, is more than 2% slower. A result below 2%
rejects this representation on the natural form and reopens the choice
between an address and a 32-bit offset.

### Outcome of the handler word on the natural form

Observed on the 14900K with the gate's pinned LLVM
([run 37789304542](https://github.com/Ming-Research/Whitefoot/actions/runs/37789304542)):
the branch at `d63883029` against its merge base `1a6a96c5b`, both compiling
the same `gen.py` output, CoreMark 2000 iterations, 7 interleaved launches,
every final CRC 0x4983.

| engine | median score | of nano | spread |
|---|---:|---:|---:|
| v2h, `loop { match }`, the branch's compiler | 5988.0 | 0.763 | 0.6% |
| v2h, `loop { match }`, the merge base's compiler | 5449.6 | 0.695 | 1.1% |
| its twin | 5449.6 | 0.695 | 0.8% |
| v2h, the `musttail` spelling, the branch's compiler | 6006.0 | 0.766 | 1.5% |
| wasmi 2.0.0 | 6644.5 | 0.847 | 0.7% |
| Silverfir-nano `5f248e44` | 7843.1 | 1.000 | 0.4% |

The natural form gains 1.099 over its base, ahead in all 7 launch pairs,
with the twin equal to the base: the criterion's CoreMark half is met, and
the phase's exit value, the prototype's 1.10, is reproduced on the natural
form. The remaining gap to wasmi is 0.763 to 0.847.

The Halo half, observed on the 14900K by Halo-wf
([run 37837639995](https://github.com/Ming-Research/Halo-wf/actions/runs/37837639995)):
Halo-wf main `c78426ef8`, whose `run` is `loop { match }`, built full-LTO by
release `wf-691ea8106920` (main `691ea8106`) and by experiment release
`wf-exp-78ff1a001486` (the same base plus only the handler word's two
commits), 6 interleaved launch pairs with a twin of the base. The handler
word's ledger line appears for `run` under the experiment and not under the
base, and the binaries differ.

| kernel | base median (s) | ratio | base spread | handler-word spread | twin |
|---|---:|---:|---:|---:|---:|
| `fib` | 0.1030 | 1.015 | 0.45% | 0.94% | 0.999 |
| `loop` | 0.4346 | 0.978 | 1.50% | 0.95% | 1.001 |

Halo's other kernels (integer-table 0.992, string-key 1.001, concat 1.000,
sort 0.999, binary-trees 1.001) stay within noise. Neither kernel is more
than 2% slower, so the criterion's Halo half is met and phase 2 exits.
`fib`'s 1.5% slowdown is outside both spreads, the opposite direction of
the prototype's 2.3% `fib` gain on the `musttail` spelling. One unverified
cause: the word widens Halo's `Cell` from 12 to 20 bytes, so `fib`'s
call-heavy path fetches more bytes per instruction. B8's tag packing
(12 to 8 bytes) or a narrower handler word would test it.

## Phase 3: the interpreter's design follows wasmi

The owner approved (Q143) that v2h's translator adopt wasmi's register,
immediate and call choices, as interpreter changes measured one at a time;
a form Whitefoot then refuses or compiles poorly is a gap to report. A
source reading of wasmi 2.0.0's translator and executor against `gen.py`
ordered the candidates:

1. A result that `local.set` or `local.tee` takes goes to the local's slot
   and to the accumulator in one operation (wasmi's `SlotAndReg` forms), so
   the next operation reading that local reads the accumulator; this
   targets the slot written and read back by the next operation (`I32AddD`
   4.7 cycles against `I32AddAD` 1.85 in the attribution).
2. Immediate operands for `i32` arithmetic, compare-branches and stores,
   instead of constants in frame slots.
3. Calls that copy no constants and carry the callee's entry in the
   operation.
4. The accumulator kept across operations until overwritten, with every
   integer operation having its accumulator forms.
5. Branches on `and` and on not-`and`.

Each step: CoreMark 2K on the 14900K against its base with a twin, adopted
at +2% or more.

**Step 0, observed** (hosted runner, run 37792262615, the branch's compiler
at `9b9f14ac3`):
- `I32Load`'s arm reads its four bytes with one 32-bit load after one
  bounds test: the host optimizer combines `gen.py`'s byte reads, so the
  per-byte spelling costs nothing and is not a gap.
- Its dispatch is the handler word's: the next element's word loaded, the
  cursor advanced, an indirect jump; the next-index bounds test remains.
- Dispatch counts on CoreMark 2K, highest first: `I32Add` 48.4M, `Copy`
  32.0M, `I32Load` 30.0M, `BrIf` 29.9M, `I32LoadD` 21.2M, `BrI32Ne` 20.9M,
  `Copy2` 17.0M, `I32Store` 15.3M; `Call` 3.0M. Calls are about 0.6% of
  dispatches, so step 3 is worth little on CoreMark; step 1 goes first.

**Step 1, the change** (`gen.py`'s `SLOT_ACC` and `acc_slot_dest`;
`interp_tail.wf`'s `set_local`, `acc_feed` and `acc_claim`):
- `I32Add`, `I32Sub`, `I32Mul`, `I32And`, `I32Or`, `I32Xor`, the three
  shifts and the five `i32` loads with their indexed forms gain `SD` forms
  (and `ASD`, `BSD` where an `A` or `B` form exists) that write slot `d` and
  set `acc` in one operation.
- `local.set` and `local.tee` that take over the last operation's
  destination choose its `SD` form and record in the translator state that
  `acc` holds that local.
- An operation reading that local, which has a form reading the operand
  from `acc`, takes it from `acc`; so does a `br_if` or `if` condition. The
  fresh-temporary path keeps priority.
- The record is cleared when `acc` changes (an operation turned into a `D`
  form), at every label (block and loop starts, `else`, `end`), after calls
  (the callee changes `acc`), host calls and `memory.grow` (the interpreter
  is re-entered with `acc` zero), and when the local is written. Between those points control reaches
  the reader only by falling through from the `SD` operation, and the slot
  always holds the same value, so the slot stays correct for every other
  reader.

**Step 1, observed on the 14900K**
([run 37801224942](https://github.com/Ming-Research/Whitefoot/actions/runs/37801224942)):
`gen.py` at `11ef14391` against `6575d3260`, both compiled by this
branch's compiler, CoreMark 2000 iterations, 7 interleaved launches, every
final CRC 0x4983. The step scores 6211.2 against 5988.0 (twin 5988.0),
1.037, ahead in all 7 launch pairs (1.025 to 1.050): adopted. v2h is now
0.795 of Silverfir-nano and wasmi 0.850. The split grew from 318 to 360
arms; compiling and checking the interpreter takes 22.8 s against 19.1 s
on that host.

**Step 2, observed on the 14900K and not adopted**
([run 37807864380](https://github.com/Ming-Research/Whitefoot/actions/runs/37807864380)):
i32 immediate operands (94 variants, 454 arms) at `e44f21820` against step
1 at `1cb4edb32`, same compiler, 7 interleaved launches, every final CRC
0x4983. The step scores 6269.6 against 6230.5 (twin 6192.0), 1.006, with
launch ratios from 0.964 to 1.016: below the +2% criterion, so it is
reverted. A hosted EPYC sample had shown about +5% with a 1.3% twin gap,
which the 14900K does not reproduce. A plausible reading, not tested: on
this core a constant's frame-slot load issues early, off the dependency
chain, so reading it from the operation instead saves little. The revert
keeps one fix found with it: a local index is bounded by the constant
slots' start, so a malformed module cannot reach a constant slot.

**Step 4, observed on the 14900K and not adopted**
([run 37815760130](https://github.com/Ming-Research/Whitefoot/actions/runs/37815760130)):
acc tracked until overwritten (6 variants, 366 arms) at `74bccff82` against
`4cad9dab9`, same compiler, 7 interleaved launches, every final CRC 0x4983.
The step scores 6211.2 against 6192.0 (twin 6211.2), 1.003, launch ratios
0.982 to 1.009: reverted.

**What steps 2 and 4 say about the attribution.** Both removed frame-slot
traffic the stage-3 attribution priced on the M5 (a slot written and read
back by the next operation, constants in slots), and neither moved
CoreMark on the 14900K, while step 1 gained 3.7%. The M5 prices do not
transfer to this core, where store-to-load forwarding is cheap. The
remaining gap to wasmi (0.795 to 0.850) is attributed next on the 14900K
itself, per handler, before any further interpreter change.

**Attribution on the 14900K** ([run 37820226964](https://github.com/Ming-Research/Whitefoot/actions/runs/37820226964)):
`perf record -e cpu-clock` (software clock, no hardware counters) on
CoreMark 2000 for v2h at `4cad9dab9`'s `gen.py` and for wasmi 2.0.0; each
of v2h's arms is its own symbol, named by the order of `run`'s match arms
(not by `gen.py --names`, whose enum order differs after step 1's
variants), with step 0's dispatch counts per kind. v2h runs 337 ms of
cpu-clock, wasmi 303 ms, an 11% gap; v2h averages 0.67 ns per dispatch.

| v2h handler | share | dispatches | ns per dispatch |
|---|---:|---:|---:|
| `I32LoadSD` | 9.9% | 29.6M | 1.13 |
| `BrTable` | 8.4% | 10.8M | 2.63 |
| `I32AddSD` | 5.9% | 38.8M | 0.51 |
| `Call` | 4.4% | 3.0M | about 5 |
| `Copy` | 4.3% | 32.0M | 0.46 |
| `I32LoadD` | 3.8% | 19.1M | 0.67 |
| `I32Load8USD` | 3.2% | 9.0M | 1.20 |
| `I32AddD` | 3.1% | 8.3M | 1.27 |

Against wasmi's comparable handlers in absolute time, the largest single
difference is the jump table: v2h's `BrTable` takes 28.4 ms, wasmi's
`branch_table_s` and `branch_table_r` 14.9 ms together, about 13.5 ms of
the 34 ms gap. Calls follow: 14.9 ms against `call_internal`'s 11.6 ms.
`I32AddD` costs 1.27 ns a dispatch against `I32AddSD`'s 0.51, which also
asks for its machine code. The next step reads `BrTable`'s and `Call`'s
arms against wasmi's handlers before changing anything.

**`BrTable` against wasmi's `branch_table_s`** (hosted runner, run 37821310401,
the same LLVM): 50 instructions against 11. wasmi reads the selector from a
slot, clamps it, loads a relative offset from the table inlined after the
instruction, and jumps through the target cell's handler. v2h in addition:
1. tests, for every jump, whether the selected entry moves a value into the
   target block (a 16-byte entry: target, source slot, destination slot, a
   flag), with a conditional copy, though CoreMark's switch moves nothing;
   wasmi selects a separate instruction for tables that carry values;
2. tests the entry index against the table's length and the target index
   against the code's length at run time: the checker cannot know that a
   table entry's target lies inside the code, which a range fact over the
   table's contents (`forall k in 0..brtab.len: brtab[k].t < code.len`,
   used per element) would prove once range facts serve ordinary proofs,
   the checker-facts line's item;
3. loads the table's base from the interpreter's context;
4. spills a register around the arm.

Items 1 and 3 are the interpreter's design; item 2 is a language gap already
on the checker-facts line; item 4 follows from the others. The next v2h step
takes item 1: a `BrTable` form without value moves for tables whose entries
move nothing.

**`BrTable` without moves, the change** (`gen.py`'s `CONTROL` and
`ACC`; `interp_head.wf`'s `BrTableN` arm; `interp_tail.wf`'s
`emit_table`):
- `BrTableN(c, start, count)` has the operands and branch-table entries of
  `BrTable`; its arm clamps the index, reads only the selected entry's
  target and jumps, with no move test and no copy. `BrTableNC` takes the
  index from `acc`.
- The translator reads every entry before emitting the operation. An entry
  moves a value under the rule a `br_if` uses: its label takes one result
  and the label's slot differs from the slot of the value below the index.
  When no entry moves a value it emits `BrTableN`, claiming `acc` for the
  index as a `br_if` claims its condition; otherwise `BrTable`, unchanged,
  which keeps reading the index from its slot since it has no `acc` form.
  The operands are put in their temporaries after the entries are read,
  which emits nothing in between that changes `acc`.
- `BrTableN` keeps the 16-byte entries: a separate array of 4-byte targets
  would add a storage to `run`, the loader and the patching of forward
  entries, while the arm uses only the entry's target field, which the host
  optimizer can load alone.

**`BrTableN`, observed on the 14900K**
([run 37825691341](https://github.com/Ming-Research/Whitefoot/actions/runs/37825691341)):
a br_table form without value moves, which CoreMark's switch takes for 9.2M
of its 10.8M table dispatches, at `684dbf76b` against `02575f56f`, same
compiler, 7 interleaved launches, every final CRC 0x4983. It scores 6289.3
against 6211.2 (twin 6211.2), 1.013, every launch pair at or above 1.003:
a real gain below the +2% criterion then in force, so it was first reverted. The per-jump move
test is therefore a small part of `BrTable`'s 13.5 ms difference from
wasmi; the two run-time bounds tests and the separate table remain, the
first of them waiting on range facts used per element in ordinary proofs.

**The phase-3 criterion, changed by the owner** (status board, 2026-10-08,
after the card on whether to relax +2%): a step is adopted when its median
gains at least 1%, every one of the 7 interleaved launch pairs is at or
above the base, the twin stays within 1% of the base, and its cost is
small (few new arms, no clear rise in checking time). Under it `BrTableN`
(1.013, every pair at or above 1.003, twin equal, 2 arms) is adopted and
restored. Steps 2 (1.006, pairs below 1.0) and 4 (1.003, a pair at 0.982)
stay reverted.

The owner replaced that criterion on 2026-10-09 (status board, phase-3
item): a step is kept when its gain is stable and not noise and it adds no
complexity or maintenance cost and fits the code's architecture; no fixed
percentage is required.

**Branch-table bounds proved at load.** `BrTable` and `BrTableN` tested two
bounds on every jump that wasmi's validated bytecode never tests: the
selected entry inside the table and the entry's target inside the code.
`BrTable` also tested its moved slots against the frame. The loader now
validates, after patching every target, that each entry's target is below
the code length, that each moving entry's source and destination slots are
below 65536, and that each `BrTable`, `BrTableN` and `BrTableNC` operation's
start plus count selects an existing entry (count excludes the default
slot). A failure rejects the load as wasm validation would. `run` states
these as quantified requirements over `code` and `brtab`, so the arms read
the entry and jump with no run-time test. Whitefoot accepted the natural
statement through `Box<Slots<...>>`, including a relation between one
container's enum payloads and another container's length, once Whitefoot#354
kept range facts read through a box across loop heads.

The first version needed two local invariants restating facts the arms
already have: `pick <= count` after `imin`, and the moved slots' bounds
before `move_slot`. Without them the checker refused the arm. The checker
line found both refusals conformant to the specification then active, yet
a gap in the natural form: the range walk saw `imin`'s result as a fresh
unknown instead of using its [ENT-3.S7] relation, and it forgets a written
window's length when a call's length-preserving postcondition names
`entry(...)`. Specification v0.131 gives the range walk the S7 operation
relations, so the three `pick <= count` invariants are gone. The moved
slots' bounds remain until the `entry(...)` postcondition gap closes
(status board item proof-bl-imin-span-annotation).

Observed on the 14900K, at `9d640d1c3` against `89ddad886`, both generators
compiled by `89ddad886`'s compiler, with a byte-identical twin of the
base, 7 interleaved launches:

| CoreMark iterations | candidate / base, median (range) | launches at or above base | twin / base, median (range) | run |
|---|---|---|---|---|
| 2000 | 1.0027 (0.9974-1.0080) | 6 of 7 | 1.0000 (0.9974-1.0026) | [38169330587](https://github.com/Ming-Research/Whitefoot/actions/runs/38169330587) |
| 20000 | 1.0048 (1.0034-1.0085) | 7 of 7 | 1.0013 (0.9995-1.0050) | [38169641172](https://github.com/Ming-Research/Whitefoot/actions/runs/38169641172) |

At 2000 iterations the score moves in steps of about 0.26%, too coarse to
separate the change from the twin; at 20000 every candidate launch is
above its base and its smallest ratio exceeds the twin's median. All
engines report the same final CRC (0x4983 at 2000, 0x382f at 20000). The
candidate's median score is 0.946 of wasmi's (base 0.940) and 0.801 of
Silverfir-nano's; wasmi is 0.847 of nano. The `BrTable` arm shrinks from 50
to 27 instructions and `BrTableN` from 30 to 20; `BrTableNC`'s arm was not
located by the name-to-arm map in that run, so its code is unverified, and
CoreMark takes `BrTableN` for 9.15M of its table dispatches. The gain is
small but stable, and the validation is the interpreter's own, as wasmi's
is, so the step is kept.

### Sequential successor bounds proved at load

**Question and proposed change.** Can the translator's terminal `Return`
remove the code-length comparison on every sequential dispatch, including
a conditional branch's not-taken path? The candidate validates the last
translated instruction at load time and promises, on success,
`forall ends(j in 0_u64..code^.inner.len) when j + 1_u64 == code^.inner.len: code^.inner[j] is Return`.
The interpreter requires this fact. Its match on the current instruction
then excludes the last index in every sequential arm; the code is read-only
through the loop. Taken branches retain their existing target checks.
This uses the active specification's variant relation ([RANGE-1], v0.169
when this was written; the conformance case `range3-pos-variant-final-stop`
has the same shape on a payload-free enum), with no local copy or repeated
invariant to help the checker. The load check names every other variant in
its own arm because an enum `match` has no wildcard arm [ERR-2]; the
generator writes them, 362 arms and 315 more generated lines in all. A
refusal by the checker or poor lowering stops this part of the experiment:
the minimal semantic witness and the refusal (rule and span) are recorded
here and reported, the interpreter source stays as it is, and no workaround
and no failing test case is added.

**Comparison fixed before measuring.** The comparison is the measurement
`interpreter-compare` of `wf-agents.toml` (`measure/interpreter-compare`), run
by the engine on the NUC and requested through `run_tests`; its first
two attempts (below) failed in the prepare step for lack of `/usr/bin/clang`
and took no timing. Everything in this section was committed (07c05d929 and
164f552c4) before the counted requests below were made.

- Two requests on the commit that carries this record, with
  `iterations=2000` and with `iterations=20000`. The base is the commit the
  change began from, whose generator and templates write the base interpreter
  source; the candidate's own write the candidate's; the candidate's compiler
  builds both, so the interpreter source is all that differs. The twin is a
  second checkout of the base, whose ratio to the base is the run's own noise.
  Every launch checks the list, matrix and state CRCs and the final CRC (0x4983
  at 2000, 0x382f at 20000).
- The metric that decides is `wall`, the launch's wall seconds, judged to the
  declared resolution of 2 in a hundred of the base's value; `cpu` (user plus
  system seconds) is recorded beside it as support and judges nothing. The
  plan first written for this experiment named user+sys CPU time and the 14900K
  workflow judged wall time with a residual check; this comparison uses the
  measurement's `wall` because that is what it judges, and the machine is
  emptied for it.
- Every request's run id, its printed result per piece (ratios, intervals,
  the twin's ratio, rounds and slices used) and its `cpu` ratio are copied
  into this record. A request whose twin is told apart from the base is invalid
  data: it is not counted, it is recorded with its twin ratio, and the request
  is made again; a request that stops for another reason (a failed step, the
  time limit) is recorded and made again once its cause is fixed or reported.
- Machine code: the handlers of `Copy`, `Copy2`, `I32Add`, `I32AddA`,
  `I32AddD`, `I32AddAD`, `BrIf`, `BrUnless`, `BrIfC`, `BrUnlessC` and `Jump` are
  disassembled from the base and candidate images that a hosted runner builds
  with the compiler of the commit to merge, and the compare and
  conditional-jump counts of each pair are read, with the full text of `Copy`
  and `BrIf`.

The floors and the residual limit of the 14900K runs below belong to the
earlier workflow's rule and do not apply to the measurement; those runs stay
as the record of what was tried.

**Rejection criterion.** Keep the change only if, in a counted request at each
of the two sizes, the measurement tells the candidate's `wall` apart from the
base's and faster, the inspected handlers lose the successor comparison, every
result is correct, and the change adds no complexity or maintenance cost and
fits the interpreter's architecture. A candidate within the resolution of the
base at either size (the gain is not told apart), a slowdown, an unstable
sign between sizes or between requests of one size, a wrong CRC, invalid timing
data, or a proof workaround rejects adoption: the interpreter sources go back
to main's and only this record is merged. The expected gain is 2% to 3%, near
the 2% resolution, so "within the resolution" is a likely outcome and
rejects; the criterion is not loosened after a result. The compiler refusing
the candidate source stops the experiment: the minimal semantic witness and
the refusal (rule and span) go into this record and the report of
observations, the interpreter source stays as it is, no workaround and no
failing test case is added.

**Evidence.** Source preparation is not evidence of compiler acceptance or
performance. Results, run ids and the verdict are added below after the
measurements; this section's criteria are not changed after them.

**Result: acceptance and machine code (hosted).** Two runs of a temporary
hosted workflow of this work (removed with it) on GitHub's ubuntu-24.04, clang
22.1.8, which builds the base's and the candidate's source with the
candidate's compiler and disassembles the handlers of both images. Run
45759837374 was on commit e1f0431cc (base 1caef2cd5, AMD EPYC 7763). After
main's compiler had moved on, run 47772923618 was on commit 3cd2d4192, whose
compiler is the one the NUC requests above used (no file under `compiler/` or
`lib/` differs between 164f552c4 and 3cd2d4192); its base is the merge base
with main, whose generator and templates are those of the NUC base (no change
under `research/experiments/match-dispatch/wasm` between 1834f51b7 and main).
This host decides no ratio. The counts below are those of run 47772923618.

- The compiler accepted the candidate source in both runs: the build step
  succeeded, so the range walk proved `pc + 1 < n` in every sequential arm of
  the 362-arm `run` from the `ends` fact, and the `ends` postcondition of the
  load check at its `Return` arm. The conformance case
  `range3-pos-variant-final-stop` had covered only the two-variant shape; this
  is the first compile of the payload-carrying enum with the conditional-branch
  not-taken edge.
- Generated source (from the same generator on both commits): `if next < n`
  351 times in the base, 0 in the candidate; 25867 and 26182 lines.
- Handlers, counted from `objdump -d` of the two images (instructions, `cmp` or
  `test`, conditional jumps; base then candidate): `Copy` 20/1/1 then 9/0/0;
  `Copy2` 24/1/1 then 13/0/0; `I32Add` 22/1/1 then 11/0/0; `I32AddA` 21/1/1
  then 10/0/0; `I32AddD` 19/1/1 then 9/0/0; `I32AddAD` 17/1/1 then 7/0/0;
  `BrIf` 26/3/3 then 25/2/2; `BrUnless` 26/3/3 then 25/2/2; `BrIfC` 25/3/3
  then 24/2/2; `BrUnlessC` 25/3/3 then 24/2/2; `Jump` unchanged 17/1/1. The
  earlier run's counts are the same except that its base `BrIfC` and
  `BrUnlessC` had 24 instructions. In `Copy` the base's `lea 0x1(%r13)`,
  `cmp %r9,%rax`, `jae` and the trap block are gone: the candidate increments
  `%r13` and jumps to the next handler, 9 instructions in all. In `BrIf` the
  not-taken path (`inc %r13`, load the next handler, advance `%r8`, `jmp *%rax`)
  no longer compares; the taken path keeps its target comparison (`cmp %rax,%r9`
  and `jbe` to the trap block).
- The earlier run also ran CoreMark on both images as a two-round trial at 2000
  and 20000 iterations with every CRC checked; both steps passed. Its ratios
  (candidate/base 0.9490 at 2000, 0.9694 at 20000, twin 1.0017 and 1.0341) are
  two rounds on a shared host and judge nothing.

**Result: 14900K runs not counted.** Six dispatches of `interpreter-compare`
on the 14900K, from main, gave no counted timing. The first two (candidate
e1f0431cc, base 1caef2cd5) were given no residual limit and no floor. The
others (candidate f6eeea63b, base ecbb44629, the merge base with main) were
given the 0.005 s limit set before measuring. Their timing is not
reinterpreted.

| run | iterations | outcome | candidate/base (95%) | twin/base (95%) | twin noise | spread (upper) | residual median / max |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 45762228469 | 2000 | timed, no limit | 0.8856 [0.7658, 0.9981] | 1.0166 [0.8205, 1.1671] | 0.1733 | 0.1187 (0.2728) | 0.0026 / 0.0904 s |
| 45762241095 | 20000 | timed, no limit | 0.9247 [0.6816, 1.1243] | 0.9258 [0.6926, 1.3772] | 0.3423 | 0.2749 (0.3798) | 1.0278 / 3.7313 s |
| 45821257675 | 2000 | residual above the limit | 0.8720 [0.6063, 1.0016] | 0.9486 [0.7573, 1.0906] | 0.1666 | 0.1215 (0.2665) | 0.0578 / 0.5154 s |
| 45822651066 | 20000 | stopped by the self-test | - | - | - | - | - |
| 45823019723 | 2000 | stopped by the self-test | - | - | - | - | - |

The twin, a byte copy of the base, differs from it by a median 12% at 2000 and
27% at 20000 in the first pair, and by 12% at 2000 in run 45821257675. The
20000 run's median residual is 1.03 s against the 0.005 s limit; single launches
of one image at 2000 took 0.39 s to 0.61 s of CPU time (run 45821257675: rounds
0 and 1 at 0.39 s, rounds 2 to 4 at 0.5 s to 0.6 s, rounds 8 and 9 at 0.58 s
with wall time equal to CPU time). The two runs stopped by the self-test (the
instrument's own CPU-bound counter did not get most of its wall time, 12:47:39
to 12:48:00 and 12:48:38 to 12:48:58 UTC, before any timing or build) ran while
a `tests` job of another `fast` run (45822829834, runner 14900k-6) had been
going since 12:46:44. The floors the timed runs would print (coremark=0.2728,
0.3799 and 0.2665) are noise, not a floor to judge with.

The cause of the first three was not isolated. Observed (checked with
`gh run view` and the jobs API): for the first pair, job `par-suite paired
(14900k)` of another work's temporary workflow, run 45748510034, was in
progress on the same machine from 03:22 UTC to past 06:05 UTC, and other works'
CI ran on it at the same time. For run 45821257675 (timing 12:38:46 to 12:39:06
UTC) the jobs API lists no other job on a runner labelled 14900k in that
window: the engine's `fast` jobs of this work and of other works (runners
14900k-2, 14900k-7, 14900k) ended by 12:38:36 or began at 12:39:22, so
repository CI jobs do not account for it and no process outside the
repository's CI is visible to the API. The 14900K serves several runner
instances (14900k, 14900k-2, 14900k-3, -5, -6 and -7 appear in these runs) for
every work's checks, including the `fast` run that `run_tests` starts, so a
quiet window is not given by the dispatch. Competing load on the pinned CPU or
its sibling thread, or a change of the core's clock after the build step's
load, would give the CPU times seen and is the inferred cause; the instrument
records neither.

**Result: floor runs.** The first run of each size, given no floor, measured
it. Both passed the residual check and count as floor measurements; the
numbers and their runs are in
[`research/experiments/interpreter-compare/RESULTS.md`](../../experiments/interpreter-compare/RESULTS.md#14900k-noise-floors-of-interpreter-compare)
(2000 iterations: run 45822634878, `coremark=0.0115`; 20000 iterations: run
45821277644, `coremark=0.0623`). The 2000 run is clean and read candidate/base
0.9329 [0.9254, 0.9507] with its twin at 0.9998 [0.9942, 1.0114]; being given
no floor, it decides nothing. The 20000 run's floor was measured while other
works' `tests` jobs shared the machine (RESULTS.md) and is wide.

**Result: deciding runs, none counted.** Each size's deciding run was given
the floor of its floor run, `residual_limit` 0.005 s and 10 rounds. Both of
the first dispatches were stopped by the self-test (the two rows above whose
outcome says so). The two redispatches ran, and neither counts:

| run | iterations | floor given | candidate/base (95%) | twin/base (95%) | twin noise | spread (upper) | residual median / max | outcome |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 45823210607 | 20000 | 0.0623 | 0.9893 [0.7279, 1.3928] | 1.0996 [0.8613, 1.7932] | 0.4660 | 0.2377 (0.7932) | 0.0012 / 4.0998 s | not counted: spread above the floor |
| 45823324268 | 2000 | 0.0115 | 0.9183 [0.5790, 1.5470] | 0.9959 [0.8182, 1.4328] | 0.3073 | 0.1246 (0.5033) | 0.4169 / 0.6069 s | not counted: residual above the limit |

Single launches took between 3.72 s and 6.57 s of CPU time at 20000
iterations in run 45823210607 (the floor run's launches took 4.1 s to 5.9 s),
and wall time was up to twice the CPU time at 2000 in run 45823324268. The jobs API lists, on other runner instances of the same machine
and overlapping the 20000 timing (12:52:05 to 12:54:40 UTC), the `tests` jobs
of `fast` runs 45822829834 (14900k-6, from 12:46:44 to 12:56:21), 45823391755
(14900k-4, 12:50:28 to 12:52:23) and 45823582922 (14900k-5, 12:51:46 to
12:53:16), and for the 2000 timing (12:57:07 UTC) two further `tests` jobs
(from 12:56:09 and 12:57:59). So the machine was not quiet in either run, and
neither run's numbers are read. No 14900K deciding run counts; the ratios of
the not-counted runs (0.9893 and 0.9183) and of the two floor runs (0.9194 and
0.9329) are not evidence, and the decision rests on the two NUC requests
recorded below.


**Result: NUC requests, prepare step failed.** Two requests of the measurement
`interpreter-compare` on commit b2a5c5006 (base b41404ac1), with
`iterations=2000` (run 47704817325) and `iterations=20000` (run 47705788859),
each failed in the prepare step before any round: the NUC had no
`/usr/bin/clang`, and `whitefootc` printed `cannot start /usr/bin/clang
--version: No such file or directory` (the measurement's script reports any
compile failure as the candidate's compiler refusing the base's source, which
is not what happened here). No timing was taken. The owner installs clang and
lld on the NUC and the two requests are made again on the commit that carries
the criterion above.

**Result: NUC requests, counted.** The two requests were made again on commit
164f552c4 (the commit that carries the criterion above; base 1834f51b7, the
commit the change began from), `iterations=2000` as workflow run 47771172312
and `iterations=20000` as run 47771625941, one slice of six rounds each, one
core. Every job of both passed: the prepare step built the base's source (and
so the twin's) and the candidate's with the candidate's compiler, which
accepted the candidate's source, and every launch passed `measure_run.py`'s
check of the list, matrix, state and final CRCs (a wrong value raises there).
The compiler is the same on this branch's head: the merge of main after
164f552c4 changed no file under `compiler/`. The requests held the NUC for 208 s
and 264 s with no wait. Ratios are candidate or twin over base, median of the
six per-round ratios and its 95% interval (with six rounds, the range of the
ratios); the base's and candidate's medians are in seconds.

| iterations | metric | base median | candidate median | candidate/base | twin/base | printed verdict |
| --- | --- | --- | --- | --- | --- | --- |
| 2000 | `wall` | 0.772637 | 0.722316 | 0.9339 [0.9226, 0.9405] | 1.0003 [0.9691, 1.0435] | lower; the twin's interval holds 1 |
| 2000 | `cpu` | 0.772033 | 0.721812 | 0.9339 [0.9229, 0.9407] | 1.0005 [0.9696, 1.0070] | reported, decides nothing |
| 20000 | `wall` | 7.4237 | 6.912777 | 0.9303 [0.9237, 0.9342] | 1.0010 [0.9910, 1.0124] | lower; the twin's interval holds 1 |
| 20000 | `cpu` | 7.422659 | 6.898175 | 0.9298 [0.9271, 0.9307] | 0.9991 [0.9944, 1.0160] | reported, decides nothing |

The candidate's launch was shorter than the base's of the same round in all six
rounds at both sizes, and its whole interval lies below the twin's at both. At
2000 the twin's interval is wide, to 1.0435, because of one round: its twin
launch took 0.8038 s of wall time against 0.7753 s of CPU time, while the other
five twin ratios lie between 0.9691 and 1.0038; the measurement counts the
request and the candidate's interval is clear of the twin's either way. Both
requests are counted: no twin was told apart from the base, no step failed.

The gain, 6% to 8% of the base's `wall` at each size, is more than the 2% to 3%
estimated before the change from the handlers' share of the dispatches. The
measurement does not isolate why. A reading that agrees with the hosted machine
code above is that the removed compare and conditional jump are about half of
each sequential handler (`Copy` 20 instructions to 9), more than the estimate's
per-dispatch step; the images' code layout also changed, and no layout control
was run (the code-placement controls cover the compute kernels only). Both are
guesses, and nothing here measures a part of the gain.

**Verdict against the criterion above: kept.** At both sizes a counted request
tells the candidate's `wall` apart from the base's and faster, by 6% to 8%; the
inspected sequential handlers lost the compare and conditional jump (`Copy`
20 to 9 instructions, `BrIf`'s not-taken path with no compare); every launch's
CRCs passed; and the compiler accepted the source with the one added `requires`
and no workaround. The change adds no hand-written source: against main the
generator and the two templates gain 78 lines and lose 81, removing 351
`if next < n` tests and 208 of the 246 trap statements, and the generated
source grows by 315 lines (26182 against 25867), the three lines a variant adds
to the load check, which the generator writes from the variant list, so a new
instruction needs no hand-written arm for it. The fact is stated where the
existing load facts about branch targets and tables are, as the load check's
`ensures` and `run`'s `requires`, and a module whose translated code is empty
or does not end in `Return` now fails the load with reason 26 where it would
have trapped at run time. What is not shown: one benchmark (CoreMark), one
machine and one core, and the cause of the gain beyond the estimate (above).


The handler-word repair distinguishes values built by emitted constructors
from values that linked code may produce. The eligibility census in
`compiler/src/backend/emitter/handler_words.rs` derives exclusions from IR:
bodyless and waiting signatures, shared-object/map shapes, opaque nominals,
context-start signatures, and the operand/result types of scheduler hand-outs
and loop splits. It follows reference/container element types and nominal
payload containment in both directions. Primitive leaves do not connect
otherwise unrelated enums. No nominal spelling selects an exclusion.
Opaque leaves also cover the executable launcher's runtime-created `Inputs`
and runtime-consumed `ExitStatus` through their actual payload graph.

This is a source audit of the repair, not executed validation. The tables
record the construction owners and dispositions; CI must establish that the
new fixtures compile, execute and retain their asserted dispatch plans.

| Producer or boundary | Source and disposition |
| --- | --- |
| Checked add, subtract, multiply, negate and absolute value | `emitter/integer.rs` enters place emission and constructs the selected Result arm through `places.rs`'s shared enum initializer. The initializer writes the tag and every family word, then the primitive writes its scalar payload through the variant view. Ordinary and handler-word results use this same path. |
| Checked division and remainder | `emitter/integer.rs` retains its domain branch before division; each branch uses the same enum initializer. The error payload still distinguishes zero divisor from signed overflow. |
| Checked numeric conversions, including float endpoints | `emitter/conversion.rs` and `conversion/float_endpoint.rs` converge on the same checked-result construction. Domain-only and exact conversions still return scalars. The added outcome branch belongs to result construction; dispatch acquires no branch or trap. |
| Source enums and propagated errors | Source `ConstructEnum` operations use `places.rs`; `lowering/builder/results.rs` emits that operation for a propagated error. First-class `insertvalue` in `emitter/operations.rs` cannot handle a handler-word enum: stored enum constructors are intercepted by place emission, and tag-only enums cannot fit a handler word. |
| Map reads, writes, insertion and absent defaults | `emitter/shared.rs` and `emitter.rs` use the map entry type from `IrShared::Map`. The C slot and emitted constant `None` stay zero-filled. Both the entry Option and its payload/containers are excluded, including when a compiler-owned constructor has a body. There is no separate Result-returning C map insertion operation. |
| Context/waiting and parallel results | `emitter/contexts.rs`, `frames.rs` and `parallel.rs` transport typed storage through emitted thunks or linked start/finish entries. Context signature types and scheduler operand/result types are excluded. Ordinary internal calls, returns, joins and whole-value transfers preserve complete selected storage. |
| Iteration, ranges and indexed helpers | `emitter/slice.rs`, `runs.rs`, `segments.rs` and `indexed.rs` synthesize pointer/count or storage descriptors, not Option/Result enums. Source/prelude helpers that return enums lower through ordinary `ConstructEnum` or calls. Indexed reduction identities are primitive constants. |
| Drop helpers and defaults | `emitter/cleanup.rs` reads tags and releases existing payloads; it creates no enum value. `Window` initialization zeroes descriptor words and raw, unoccupied capacity, not live elements. Array/Buffer/Segments fills copy an initialized value with its complete selected layout; box/run allocation and growth use emitted stores or typed copies. Global constants admit scalars, arrays and structs, not payload-enum constructors. |

The C boundary inventory is grouped by the owner of the ABI, including its
platform implementations and the emitter sites that reach it:

| C units and boundary | IR evidence and disposition |
| --- | --- |
| `concurrent_map.c`, `keyed_table.c`: `wf__shared_map_new`, table entry/hold/read-selection, scan, clear, swap, drain and key-set operations | Shared-map shape supplies the state and Option entry types, including nested values. `concurrent_map.c` zeroes its absent slot and fresh slots in direct, held and multi-key paths. All keep ordinary layout. Keys and key-set backing are byte ranges (`u8`) and descriptor words; they contain no nominal payload. Shared map cleanup uses the same excluded entry type. |
| `completion/bridge.c`: `wf__shared_*`, atomic groups and watches | Shared-object shapes exclude state recursively, including maps inside a shared state. Header counters, locks and watch/hold records have private C layouts and no source enum. The C allocator initializes the shared header; emitted code initializes the state, which remains conservatively excluded as runtime-managed storage. |
| `ordinary_values.c`, its `ordinary_values.ll` ABI wrappers, `windows_runtime.c`: args/text/path, clocks, filesystem, sockets, process and stop APIs | These cross bodyless IR signatures even when called by a function whose own body is emitted. Parameter/result closure excludes every nested Option/Result, error, endpoint and opaque value. `wf__ordinary_inputs` and `wf__ordinary_exit_code` are launcher calls; `driver/launcher.rs` only supplies the fixed Inputs/opaque status shapes, covered by opaque-leaf closure without a type-name exclusion list. |
| `completion/bridge.c`, `runtime.c`, `file_adapter.c`, `file_posix.c`, `file_windows.c`, `linux_io_uring.c`, `windows_iocp.c`, `wait_host.c`, `wait_windows.c`, `stop_signals.c` | Linked waiting signatures supply the source-visible types to exclude. Native start/finish bodies translate completion records into those results. Ring/port records, socket addresses, deadlines and stop notifications below that boundary are native records or scalars; they do not independently synthesize another source nominal. `emitter/frames.rs` emits the start/finish calls. |
| `completion/bridge.c`: context allocation/prepare/launch/join/root APIs | `ContextStart`/`ContextStartBound` signatures and waiting signatures exclude their boundary types. Emitted thunks construct results; the runtime schedules their storage. Local emitted values in coroutine frames are still constructed by emitted code, rather than synthesized from allocator bytes. |
| `sched/core.c`, `sched/entry.c`, `sched/prim_host.c`, `sched/prim_windows.c` | `emitter/parallel.rs` and `frontier.rs` use scalar budgets and emitted call frames. Handed-out call and `LoopSplit` operand/result types seed exclusion. The runtime deque and lane metadata contain native records; emitted thunks own typed argument/result stores. |
| `wf_floor.c`, `wf_floor_windows.c`, diagnostic calls in `emitter/floor.rs` and `emitter.rs` | Stack/heap exhaustion records and diagnostics carry native counters or byte messages, never a source enum. `malloc`/`free` only allocate/release raw storage; emitted box, array, run and segment initialization owns the live values. |
| Root `floor_probe.c`, `ordinary_values_probe.c`, `concurrent_map_test.c`; `completion/*probe.c`, `completion/harness.c`, `completion/shared_object_test.c`; `sched/*probe.c`, `sched/smoke.c`, `sched/grant_observer.c`; `backend/tests/*.c` | Test/probe consumers of the preceding ABIs, not additional production value producers. Their independently linked source values use the bodyless-signature boundary; no test name or probe switches layout selection. |

Regression coverage is in `compiler/src/backend/tests/match_dispatch.rs`:
checked addition, checked conversion, checked absolute value and checked
division each produce successful and failing results consumed by a split
Result loop, require both arm-address stores, require the handler-word ledger
line and require successful native execution. Before the repair, emission of
these selected memory-only primitive results fails with `InvalidIr`.
The map case reads an absent entry, reads a fresh write-locked slot before
filling it, then reads the present value. It requires ordinary dispatch tables
for the Option family and a separate enum enclosing the map payload, and a
handler word for an unrelated enum in the same program. Before the exclusion
repair the ordinary-layout assertions fail, and an absent/fresh read can call
through a zero handler. Disabling all handler words would fail the unrelated
enum control. These are predicted failures from inspection; no before/after
execution was performed on the editing machine.

CI must run these backend cases, existing integer/conversion and payload-enum
coverage, the full project gate and platform I/O/runtime checks. It must also
confirm Rust formatting/lints and the retained split families on supported
host conventions. This repair changes no specification rule, conformance
verdict or runtime map initialization, and leaves the implementations of
the existing dispatch forms unchanged; it changes which form the affected
enums receive, from handler-word addressing to tag-and-table dispatch.

### Handler RBP preservation and tail targets on LLVM 22

**Question and rejection criterion, written before measuring.** The v2h
interpreter's small handlers run 6 to 10 instructions more than wasmi's
(checked on the pinned LLVM 22 on 2026-10-13, seventeen handlers). Two of the
extra instructions are the backend's, not the interpreter's: handlers that use
RBP as a scratch register save and restore it, and each indirect tail jump
loads its target into one register and copies it to another. Can ordinary LLVM
emission remove either without changing the eleven-integer-argument budget?

- RBP: the change is kept only if (1) no handler of the interpreter built on
  the pinned LLVM 22 pushes or pops RBP while the C-convention boundary around
  the chain preserves it once, (2) CoreMark prints its recorded CRCs, (3) on
  the 14900K the candidate's CPU time on CoreMark is below the merge-base
  compiler's by more than the same-binary twin differs from the base in the
  same run, and Halo's `fib` is not slower, and (4) a host whose clang does not
  honor the attribute, Apple clang included, emits the text it did before.
  It is rejected if the attribute only parses, leaves a temporary-register
  save in a handler, loses the caller's RBP, or breaks direct or indirect
  `musttail`.
- Tail target: an emitter change is rejected if it changes the parameter budget
  or needs a physical-register workaround.

**RBP mapping.** In LLVM 22.1.8 the save set of a function with the string
attribute `"no_callee_saved_registers"` is empty: [`getCalleeSavedRegs`
returns `CSR_NoRegs_SaveList` before it looks at the calling
convention](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86RegisterInfo.cpp#L258),
overriding the set that `preserve_nonecc` keeps RBP in. [Call
lowering](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86ISelLoweringCall.cpp#L2602)
gives a call that carries the attribute the preserved-register mask of the GHC
convention, which preserves nothing. Both sides are needed: a callee that saves
nothing under a caller that still counts on RBP surviving would be wrong code.
The change puts the attribute on every part definition and every call into or
between parts, and on the one call that an entry function makes into the chain
(below); the enclosing function carries none and calls the entry function,
which keeps RBP, so RBP is saved once around the whole chain. The [musttail
verifier](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/IR/Verifier.cpp)
checks conventions, prototypes and ABI attributes of parameters, not agreement
on this target-specific string attribute, so the emission tests check every
definition and call explicitly. The always-inlined dispatcher's cloned
`musttail` becomes an ordinary call in the entry function when inlined, and
keeps the attribute.

What the first design did, and why it changed. In the first design the
enclosing function, which has the C convention, called the chain with the
attribute on the call, so it saved every register its own convention keeps. The
assembly that a failing probe test printed for that shape on the Linux runner
with LLVM 22 (fast workflow run
[45760340146](https://github.com/Ming-Research/Whitefoot/actions/runs/45760340146),
commit 4cff5d48c5c3480a00049f77eefb9f7630864739) has `probe_entry` push RBP, R15,
R14, R13, R12 and RBX once each, plus one alignment push, around its one
call and pop them after it, while the handler and the direct tail transfer
contain no push or pop. The full sanitizer workflow of this change
([run 45865199275](https://github.com/Ming-Research/Whitefoot/actions/runs/45865199275),
job `asan programs`) failed in
`programs::heap::owned_link_cursors_walk_edit_and_reset_lists_and_trees`: the
program ended on SIGSEGV with no sanitizer report, which is what the floor
runtime's fault handler leaves (it restores the default disposition and
re-raises, `wf_floor.c`). The same test run in a child of a diagnostic test (a
commit object, not merged) under AddressSanitizer passed without the attribute
([run 45867399618](https://github.com/Ming-Research/Whitefoot/actions/runs/45867399618))
and failed with it ([run 45867397074](https://github.com/Ming-Research/Whitefoot/actions/runs/45867397074)),
and the registers its fault handler printed
([run 45867847938](https://github.com/Ming-Research/Whitefoot/actions/runs/45867847938))
were `rip` equal to the faulting address, `0x7145017e25c0`, an address in no
loaded module, with RBP and RSP in the stack mapping a frame apart: an
instruction fetch from a data address.

The sanitized assembly of the first design's enclosing function, printed by the
assembly test while it failed on a variant that called the chain directly (a
commit object, not merged), realigns the stack (`andq $-32, %rsp`), reserves its
frame, and saves RBP around the attributed call, `pushq %rbp`,
`callq *16(%r9)`, `popq %rbp`. The host therefore did preserve RBP across that
call, and an RBP that the call left clobbered is not what failed. This record
does not establish what the crash was.

The enclosing function calls an entry function, `<function>.enter`,
which has the parts' convention without the attribute, is never inlined and
never turns its call into a jump (`noinline`, `"disable-tail-calls"="true"`),
and repeats the parts' parameters one for one. Its convention preserves RBP, so
the enclosing function calls it as it called the chain before the attribute;
its one call into the chain, the header's transfer after inlining, carries the
attribute, so the entry function is the one place that saves RBP. With this
shape the same program test passed under AddressSanitizer (a diagnostic
commit over the heap, containers, text and traversal program tests,
[run 45870333883](https://github.com/Ming-Research/Whitefoot/actions/runs/45870333883)).
The extra cost is a call and a return for each entry into a chain; whether the
handlers' saving outweighs it is the measurement below. The attribute is still
written only where the probe passes, and the entry function only where the
attribute is.

An unknown string attribute is accepted by every LLVM, so acceptance does not
qualify it. The host probe assembles a module with handlers that clobber RBP
through inline assembly, direct and indirect guaranteed tail calls, an
always-inlined dispatcher, an entry function of the parts' convention and a C
function that calls it, with the attribute on every part definition and call
into or between parts and on the entry function's call into the chain, and
requires no mention of `%rbp` in the handlers and one push and one pop in the
entry function. Its module without the attribute must fail the same
requirement, and so must the module that carries the attribute on definitions
only; the toolchain tests check both. The probe runs only where the compiler's
own host is x86-64 and `preserve_nonecc` was accepted; elsewhere, Apple clang
and AArch64 included, no attribute is written and the emitted text is what it
was. The probe's fact is part of the entry-module cache key, so a host-clang
change does not reuse text with the old private ABI.

This removes callee preservation of RBP used as a temporary. It does not remove
a frame pointer a function genuinely requires: [frame
lowering](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86FrameLowering.cpp)
can independently require RBP, as it does for the enclosing function of a
sanitized build. A test of the emitted assembly under AddressSanitizer's
instrumentation checks that the only call into the chain is the entry
function's, and that the entry function holds the one save and one restore of
RBP.

Two small programs on the Linux runner did not reproduce the crash. In the
first (a test of commit d1b202350, since replaced), a C-convention function
with an over-aligned local and a frame pointer calls a part that clobbers RBP
directly under the attribute; the program returned the right result where the
test expected it to fail. In the second,
the same part reads its stack pointer at its first instruction: the low four
bits are 8, as the ABI gives a function entry, both when the call goes through
the entry function and when it is direct (a test of commit 842f2c98d, run
[45872220501](https://github.com/Ming-Research/Whitefoot/actions/runs/45872220501);
the test and its helpers were removed after the run because neither shape
failed). Neither a clobbered frame pointer nor a misaligned entry explains the
failure in that program, so what separates the two shapes there is not known;
the sanitizer workflow's program run is the check that the entry function
shape works.

**Tail target: no emitter repair.** The target of an indirect tail call must be
in the register class [`GR64_TC`](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86RegisterInfo.td#L631),
RAX, RCX, RDX, RSI, RDI, R8, R9 and R11 outside Win64: R10 is not in it, and
[the patterns for an indirect
`X86tcret`](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86InstrCompiler.td#L1360)
take a target of `ptr_rc_tailcall`, [that
class](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86InstrOperands.td#L137)
on this target. Folding the target's load into the jump is allowed only
through [the pattern for a tail call with at most six register
operands](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86InstrCompiler.td#L1374)
([`X86tcret_6regs`](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86InstrFragments.td#L679)).
With eleven outgoing integer arguments the parts' tail jump has one register of
`GR64_TC` left and may not fold the load, so the extra load and register copy
are the backend's. Ordinary IR has no operand that chooses the register class.
Changing the convention, passing more arguments on the stack, weakening
`musttail` or writing inline assembly would change the agreed lowering rather
than lift the constraint, so no emitter change was made for it. An allocation
might incidentally avoid the copy after another change; that would not remove
the constraint.

**Convention alternative.** The GHC convention has no callee-saved registers,
so it needs neither the attribute nor its probe, and it exists in LLVM 18.
[`CC_X86_64_GHC`](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Target/X86/X86CallingConv.td#L691)
passes integers in R13, RBP, R12, RBX, R14, RSI, RDI, R8, R9 and R15, ten, and
floating-point values in XMM1 to XMM6, against `preserve_nonecc`'s eleven
integer and eight floating-point registers on the parts' tail-call transfer.
Under the current decision a loop that needs the eleventh integer register would
put one unchanging value in an enclosing-frame slot that every part reads. It
has not been measured whether v2h or Halo loops would still split, what those
loads cost, or whether the tail-jump copy goes away, so the decision records the
attribute and leaves this convention as a refused alternative to reopen with
that measurement.

**Measurement protocol.** The machine-code check compiles v2h with
`research/experiments/match-dispatch/wasm/gen.py` under the compiler of the
candidate and of the merge base, takes every `wf_run.arm.*` and cold symbol's
disassembly, counts pushes and pops of RBP and tail-jump register copies, and
runs the 2000-iteration CoreMark with its four CRCs. The timing is the
measurement `compiler-compare` of `wf-agents.toml`
([`measure/compiler-compare`](../../../measure/compiler-compare), described in
the [README](../../experiments/compiler-compare/README.md)): the same
interpreter built by the candidate and the base compilers and a twin of the
base as the control, the seconds of the pieces `coremark` and `fib`, judged by
the engine's rounds on the NUC.

**Probe cost, measured on 2026-11-26.** The register probe is one more
`clang -x ir -S -O2` of a small module in every process that reads the
toolchain facts, on x86-64 hosts that accept `preserve_nonecc`. On the Linux
x86-64 runner of the fast workflow (LLVM 22,
[run 45799614045](https://github.com/Ming-Research/Whitefoot/actions/runs/45799614045),
one run, five calls of each probe in a process that had already prepared the
toolchain), the register probe took 14.8 to 22.0 ms (median 20.6 ms), against
13.8 to 18.7 ms for the `preserve_nonecc` probe, 11.6 to 18.9 ms for the
no-capture probe and 12.9 to 17.1 ms for the `llvm.coro.end` probe, and the
first call of `prepare_toolchain`, which runs all four, took 73 ms. The register
probe is therefore about a quarter of the facts' start-up cost and 15 to 22 ms
for each compiler process; this is a single measurement and a bound on the
order of magnitude, not a distribution.

**Machine-code result of the first design, 2026-11-26.** In this design the
enclosing `wf_run` was the boundary, with no entry function, which the
sanitizer run above showed wrong. The temporary check of this change
([run 45800602184](https://github.com/Ming-Research/Whitefoot/actions/runs/45800602184),
candidate commit 762131d5bb, LLVM 22 on the Linux runner, v2h built by the
candidate and by the merge-base compiler) disassembled every `wf_run.arm.*`
and cold symbol, 362 handlers each. The candidate has no push or pop of RBP in
any handler (0 of 362); the merge-base build has them in 92. Its `wf_run`
boundary has one push and one pop of RBP (42 instructions).

**Machine-code result of the entry-function design, 2026-11-26.** The same
check on commit 4ca5ef6d1
([run 45870325414](https://github.com/Ming-Research/Whitefoot/actions/runs/45870325414),
job `handler-code`, adapted to the entry function) found 362 handlers in each
build; the candidate has no push or pop of RBP in any of them (0 of 362) and the
merge-base build has them in 92. The candidate's `wf_run.enter` has 4
instructions, one push and one pop of RBP; the enclosing `wf_run` is reported
and not checked. The handlers hold 10253 instructions in the candidate and
10522 in the base. `I32Clz` and `I64Clz` go from 25 instructions with one push
and two pops to 22 with none, and `GlobalSet` from 25 with one push and one pop
to 23; `I32Sub`, `I64Sub`, `I32And` and `I64And` save no RBP in the base either
(22 instructions in both builds), so the check requires its control only of Clz
and GlobalSet and reports the others. The tail-jump register copy remains: 329
handlers end in a copy into the jump register in both builds, as the
target-class constraint above predicts. The candidate's 2000-iteration CoreMark
prints the four recorded CRCs (0xe714, 0x1fd7, 0x8e3a, 0x4983). These are
instruction counts and a correctness check; they say nothing about speed, which
only a timing measurement can. The workflow that ran these checks,
`.github/workflows/tmp-handler-rbp.yml`, was a temporary file of the work
branch; it is not part of the merge, and its last version is the one in commit
d1b202350.

**Machine-code result after main was merged, 2026-12-06.** 129 files of
`compiler/` differ between commit 4ca5ef6d1 and commit 53e3529f6, the merge of
main b41404ac1 (`git diff --stat 4ca5ef6d1 53e3529f6 -- compiler/
.github/llvm-major`; most of them come from main, among them the lowering, the
semantic checker, the emitter, the driver and the toolchain, and the branch's own
later edits are tests and comments), so the result above does not describe that
head, and the check was run again on commit 382d60d6e, which is that merge plus
the temporary workflow file and nothing else
([run 47701047379](https://github.com/Ming-Research/Whitefoot/actions/runs/47701047379),
job `handler-code`, every step succeeded; the workflow file is the one of
d1b202350, unchanged). Its base is the merge base with main, which is b41404ac1,
the main commit merged in 53e3529f6 (the run's manifest is in an artifact that
needs credentials, so it was not read). Both builds have 362 handlers. The
candidate has no push or pop of RBP in any (0 of 362) and the base has them in
101; the handlers hold 10219 instructions in the candidate and 10512 in the base.
`I32Clz` and `I64Clz` go from 25 instructions with one push and two pops to 22
with none, `GlobalSet` from 25 with one push and one pop to 23; `I32Sub`,
`I64Sub`, `I32And` and `I64And` have 22 instructions and no RBP save in both. The
tail-jump register copy remains in 304 handlers of both builds (329 at
4ca5ef6d1; both builds moved, so main's changes moved it and this one did not).
The candidate's `wf_run.enter` has 4 instructions, one push and one pop of RBP;
the enclosing `wf_run` has 40 instructions and also one push and one pop of RBP,
as the base's `wf_run` does (reported, not investigated). The candidate's
2000-iteration CoreMark prints the four recorded CRCs (0xe714, 0x1fd7, 0x8e3a,
0x4983). Main was merged again afterwards (9f86fcf52, main 1eb6294aa), and
`git diff 382d60d6e 9f86fcf52 -- compiler/ .github/llvm-major` is empty: that
merge changed only `spec/next/` and one research chapter, so the compiler this
run measured is the compiler of that head. A later merge of main that changes a
source read by emission needs the check again.

**Timing request, 2026-12-06: no result.** The measurement `compiler-compare`
(argument `sizes=1000`; base b41404ac1) was requested on commit 53e3529f6 and its
prepare phase failed in the base checkout, before the candidate was built, with
`whitefootc: cannot compile restricted child unit: No such file or directory (os
error 2)`
([run 47703593389](https://github.com/Ming-Research/Whitefoot/actions/runs/47703593389)).
The message comes from the compiler's launch of the host clang
(`compiler/src/bin/whitefootc.rs`), and the compiler that failed is main's, not
this change's. Which file was missing on the runner is not established. This
record therefore has no timing and makes no claim about speed.
