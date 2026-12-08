# Rewrites from the analysis phase, compared with today's lowering

## Question

Item #526 (C1b of #451) writes the rewrite steps of #451's conclusion 4.5,
which take a function's analysis phase (`compiler/src/ir/analysis.rs`) to
the run phase the backend reads. Today's lowering (`compiler/src/lowering/`)
stays the path that generates code. The question is whether the rewrites
give the same run-phase IR as today's lowering for every function that is
lowered, and, where they cannot, which deliberate differences remain and why.

## The comparison

The comparator is `compiler/src/ir/compare.rs`.

- Blocks and functions are compared by position. The work estimate, loop
  depths, call indices and the emitter all read positions, and #527 compares
  images byte for byte.
- Values are renumbered on each side in definition order: function
  parameters, then each block in index order, its parameters and then its
  instruction results. A value that is used but never defined takes the next
  number at its first use. A slot that nothing defines or uses has no
  position under the renumbering, so its type is compared as one of a
  multiset, after the numbered values.
- The two renumbered functions are then compared with the equality the IR
  derives. A field the renumbering missed keeps each side's own numbers, so
  it shows as a difference, never as a false equality. A test maps every id
  to one sentinel and checks that a function's text then names no other id.
- A program's own tables (nominals, ceilings, elements, constants,
  actualization, the recursion budget, sequential refusal and the function
  count) are compared with the same equality.

A function is *equal*, *equal under* the normalizations it needed, or
*failed*. A failed function is reported at the first difference left after
every admitted normalization.

A compiler with debug assertions takes every program it lowers through the
rewrites as well (`compiler/src/driver.rs`, `lower_selected`) and compares
the two; the module it emits is always today's lowering's. A function whose
rewrite stopped, a step's output the validator refused included, is *not
rewritten*: today's lowering stands in for it, and for each helper its
lowering synthesized, so that the other functions still see its calls and
estimates as today's lowering gives them, and the report names the step that
stopped. Under the criterion below a function not rewritten is a failure.
The build stops with an internal lowering failure at the first function
that failed or was not rewritten, naming it and the first difference, as the
owner chose (#526, the question `comparison-in-debug-builds`); only the
builds that report the comparison go on.

`whitefootc --lowering-comparison [--par] (SOURCE... | --graph G --entry E)`
builds the program as an ordinary build does, without a cache, links
nothing, and prints one line for each function (`equal`, `equal under`,
`failed` with the first difference, or `not rewritten` with why), a line
for differing program tables, and a line of totals
(`compiler/src/lowering/rewrite/report.rs`). The temporary workflow
`tmp-lowering-comparison.yml` runs it over every corpus and mode of the
coverage table and gives each one's totals, the reasons functions were not
rewritten and the places they failed.

## Criterion, fixed before any corpus run

The rewrites pass when every lowered function, in every corpus and mode of
the coverage table below, is equal or equal under admitted normalizations.
The number of failed functions must be zero.

## The rule for admitting a normalization

A normalization (`IrNormalization`) is applied to both sides before the
equality. It is admitted only when all of the following hold:

1. It removes exactly one deliberate difference of the rewrite design,
   stated with its cause.
2. It never stands for a construct the rewrites do not handle yet. An
   unported construct is a failure.
3. It comes with two tests: its difference alone compares equal under it,
   and the same difference plus an unrelated change in the same function
   still fails.

Each normalization records its cause, the first function that showed it,
and its count per program and mode. #527 resolves each one by image
comparison and timing, or by removing the difference.

### Undefined value slots

- What it removes: value ids that no parameter or instruction defines and
  nothing uses, together with their types.
- Cause: the rewrites never renumber (#451 4.1, the convention of today's
  block-parameter passes), and the analysis phase holds ids for contents and
  proof instructions that no run-phase instruction defines.
- Why it is counted: the backend walks every slot's type
  (`backend/emitter.rs` `value_types()`), so the slots can change what is
  emitted.
- How #527 resolves it: compact the ids, or compare images.
- Admitted before any corpus run. Its tests are
  `undefined_value_slots_alone_compare_equal_under_their_normalization` and
  `undefined_value_slots_with_another_difference_still_fail` in
  `compiler/src/ir/compare/tests.rs`.

## The steps

The owner chose, between one pass from the analysis phase and several
steps on the one IR, several steps (#526, the question `rewrite-steps`).
Each step rewrites the function in place and the validator checks its
output against the phase it produces
(`compiler/src/lowering/rewrite/mod.rs`).

1. Attaching (`attach.rs`): the proof instructions are erased. Phase
   `Attached`.
2. Expanding (`expand/`): each lowering that reads statement structure is
   done while the regions are still there, and writes placeholders, which
   only the phase `Expanded` admits: a spawn's context start, await and
   join (`contexts.rs`), an atomic statement's steps (`atomic.rs`), a
   byte-walk loop's probe (`probe.rs`), and a counted loop that may be
   split [PAR-2], outlined into a chunk of its own behind a loop-split
   placeholder (`chunks.rs`). The step also writes down the order in which
   today's lowering allocates the blocks.
3. Representing (`represent.rs`): every root gets its storage and every type
   its target form in one step, because the IR's address type names only a
   target type (`IrAddressed`, `compiler/src/ir.rs`). The placeholders
   become run-time operations, but the loop split, which needs its chunk
   represented first. Phase `Run`. The step reads no checked statement. Of
   the regions the expanding step leaves, it reads the kind, parent and
   entry block of an instruction's origin region, where the statement form
   decides a representation: whether a match reads its scrutinee through an
   address, because an arm borrows or holds a payload below it; the address
   an arm's payload binder borrows from; whether a release inside an atomic
   block happens at the block's end; and which variant's payloads an arm's
   `..` releases.
4. Completing (`complete.rs`): each outlined chunk is represented and
   ordered, and its captures pruned when its frame is estimated too wide,
   as today's lowering does; a frame that then fits the lane gives the
   split, its chunk and its splitter, and one that does not puts the
   chunk's blocks back where the loop was. Representing leaves the loop
   split's placeholder for this step, so the validator checks the two
   steps' output together, a chunk's as well as its function's.
5. Ordering (`order.rs`): the blocks are put in the written order, which
   the loop-depth and work estimates read by position.
6. The block-parameter, weight and call-grain passes of today's lowering,
   unchanged.

The placeholders are `ContextStart`, `ContextAwait`, `ContextJoin`,
`Atomic`, `ByteProbe`, `LoopSplit` and `GuardedCall`
(`IrAnalysisInstruction::admitted_in`, `compiler/src/ir/analysis.rs`): seven,
not the fifteen or so the plan estimated from today's run-time operations,
because one placeholder stands for each statement form an expansion
replaces, and the run-time operations it becomes are chosen in the
representing step. A loop split's placeholder lists every indexed family
its chunk reaches, the families of an enclosing split's leaf included, with
the place of each run and of the block a leaf is given a copy of.

## Coverage, by corpus and mode

| Corpus | Plain | `--par` |
| --- | --- | --- |
| conformance run cases | gate (`OverlapLowering::Off`) | `sanitizers.yml` (`OnWithCallGrain`, gate profile) |
| `tests/programs` | temporary workflow | gate (`On`) |
| apps/firn | temporary workflow | gate (`On`), temporary workflow |
| Halo-wf, at the commit `measure/compiler-compare` pins | temporary workflow | temporary workflow |
| Snowghost-wf main | temporary workflow, or its rejection recorded | temporary workflow |

## Results

### The corpus survey

The commit ffb16c4df of this work's branch, whose rewrites are those of the
commit the work merges, `tmp-lowering-comparison.yml`, check run
147094216310 (2026-12-07). A program is a source bundle or a graph entry;
every one compiled, none refused. Halo-wf is at the commit
`measure/compiler-compare` pins; Snowghost-wf is its main, which the
compiler now accepts, so its functions are compared
(the question `snowghost-coverage`).

| Corpus | Mode | Programs | Functions | Equal | Equal under `UndefinedValueSlots` | Failed | Not rewritten |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| conformance run cases | plain | 873 | 61,189 | 58,969 | 2,220 | 0 | 0 |
| conformance run cases | `--par` | 873 | 61,430 | 59,091 | 2,339 | 0 | 0 |
| `tests/programs` | plain | 148 | 13,100 | 11,151 | 1,949 | 0 | 0 |
| `tests/programs` | `--par` | 148 | 13,274 | 11,252 | 2,022 | 0 | 0 |
| apps/firn | plain | 1 | 761 | 146 | 615 | 0 | 0 |
| apps/firn | `--par` | 1 | 787 | 159 | 628 | 0 | 0 |
| Halo-wf | plain | 5 | 5,493 | 712 | 4,781 | 0 | 0 |
| Halo-wf | `--par` | 5 | 5,645 | 796 | 4,849 | 0 | 0 |
| Snowghost-wf | plain | 26 | 11,020 | 1,964 | 9,056 | 0 | 0 |
| Snowghost-wf | `--par` | 26 | 11,573 | 2,243 | 9,330 | 0 | 0 |

`UndefinedValueSlots` is the one normalization admitted, and the only one
any function needed. The criterion holds: no function failed or was not
rewritten in any corpus or mode.

Before the last constructs were ported (the commit 27c57252f, check run
147073730952), the survey had no failed function and these not rewritten,
each a construct, not a category: range splits whose indexed families calls
update (conformance 8, programs 8, Halo-wf 5, Snowghost-wf 7, under
`--par`), and splits inside splits with indexed families (programs 2,
apps/firn 1, Snowghost-wf 7), with the helpers their lowering synthesized.

### The gate's builds, with the stop

The commit fc7320b3c, `tmp-debug-comparison.yml`: the gate's unit parts
1/4 to 4/4 and corpus parts walk-1/3 to walk-3/3, receipts and rest, and the
conformance run cases built under AddressSanitizer (`OnWithCallGrain`) in
three parts, all passed with every build stopping at a disagreement. The
gate and `sanitizers.yml` on the revision to merge are the record of that
revision.

### The control

The commit 855f4afd3 swaps the operands of a counted loop's increment in
the expanding step (`exact_increment`, `compiler/src/lowering/rewrite/expand/mod.rs`);
the commit 76b998370 reverts it. On the control, fast run 47957858721:

- `conformance/par2-pos-indexed-add-wrap` failed: `whitefootc: lowering
  failure in Lowering`, `the rewrites from the analysis phase disagree with
  the lowering: reduce: failed: block 5 instruction 1: lowering gives ...
  arguments: [IrValueId(6), IrValueId(21)] ..., the rewrites give ...
  arguments: [IrValueId(21), IrValueId(6)]`.
- `programs::runs::a_run_of_store_backed_runs_is_a_block_pool` failed:
  `CompilationFailure { stage: Lowering, kind: Lowering, ... the rewrites
  from the analysis phase disagree with the lowering: pool_new: failed:
  block 5 instruction 1: ...`.

On the revert, fast run 47957863467, both passed.
