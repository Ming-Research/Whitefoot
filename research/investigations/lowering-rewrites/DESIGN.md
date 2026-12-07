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
rewrite stopped is *not rewritten*: today's lowering stands in for it, and
for each helper its lowering synthesized, so that the other functions still
see its calls and estimates as today's lowering gives them, and the report
names the step that stopped. Under the criterion below a function not
rewritten is a failure.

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
   represented first. Phase `Run`.
4. Completing (`complete.rs`): each outlined chunk is represented and
   ordered, and its captures pruned when its frame is estimated too wide,
   as today's lowering does; a frame that then fits the lane gives the
   split, its chunk and its splitter, and one that does not puts the
   chunk's blocks back where the loop was.
5. Ordering (`order.rs`): the blocks are put in the written order, which
   the loop-depth and work estimates read by position.
6. The block-parameter, weight and call-grain passes of today's lowering,
   unchanged.

Placeholders so far: `ContextStart`, `ContextAwait`, `ContextJoin`,
`Atomic`, `ByteProbe` and `LoopSplit` (`compiler/src/ir/analysis.rs`).

## Coverage, by corpus and mode

| Corpus | Plain | `--par` |
| --- | --- | --- |
| conformance run cases | gate (`OverlapLowering::Off`) | `sanitizers.yml` (`OnWithCallGrain`, gate profile) |
| `tests/programs` | temporary workflow | gate (`On`) |
| apps/firn | temporary workflow | gate (`On`), temporary workflow |
| Halo-wf, at the commit `measure/compiler-compare` pins | temporary workflow | temporary workflow |
| Snowghost-wf main | temporary workflow, or its rejection recorded | temporary workflow |

## Results

None yet. This record is written before any corpus run.
