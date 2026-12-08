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
`tmp-lowering-comparison.yml`, removed before the merge, ran it over every
corpus and mode of the coverage table and gave each one's totals, the
reasons functions were not rewritten and the places they failed; its file
is in the history of this work's branch.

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
   `Attached`. Each root's storage is then chosen from the attached phase
   (`storage.rs`), once for the function and every chunk and wake callback
   outlined from it, which share its roots: an owned root is kept in a slot
   of the frame when a read, move, write or borrow anywhere in the function
   reaches it in place, as the analysis phase marks each one from its
   checked form (`in_place`, `compiler/src/ir/analysis.rs`), and is held as
   values otherwise. The byte probe, the representing step and the overlap
   groups all read that choice.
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
   represented first. Phase `Run`. Of the checked function it reads the
   parameters and the declared reads and writes, and, for a chunk whose
   split keeps indexed families, the checker's place map
   (`CheckedPlaceMap::for_function`), which walks the checked statements to
   resolve a cell's run through references [OWN-7]. Of the regions the
   expanding step leaves, it reads the kind, parent and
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
   steps' output together, a chunk's as well as its function's. It also
   leaves every other helper a statement needs, a guarded call's guard
   function, a spawn's context wrapper and a helper guard's wake callback,
   for this step, which files them in statement order among the splits'
   splitters and chunks, as today's lowering reserves each helper where it
   lowers its statement; their ordinals and names follow from that order.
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
| apps/firn, until main deleted it | temporary workflow | gate (`On`), temporary workflow |
| Halo-wf, at the commit `measure/compiler-compare` pins | temporary workflow | temporary workflow |
| Snowghost-wf main | temporary workflow, or its rejection recorded | temporary workflow |
| Firn-wf's firn-test, at the commit `.github/measure-programs.pin` names and at its main | temporary workflow | temporary workflow, and every build of it a measurement makes with the candidate's compiler |

The programs outside this repository are also compared as the
measurements build firn-test, `--par --par-call-grain off`. Firn-wf joined
the survey when a build of firn-test by a compiler with debug assertions
stopped (below).

After the survey below, main deleted apps/firn (the commit 4087f0449) and
moved its users to Firn-wf's firn-test, so the gate no longer builds it. Its
rows below are those of the survey's day; Firn is covered since by the
Firn-wf rows and by every build of firn-test that a measurement makes with
the candidate's compiler, which has debug assertions and so stops at a
disagreement.

## Results

### The corpus survey

The commit cfdd70be4 of this work's branch, `tmp-lowering-comparison.yml`,
check run 147245482855 (2026-12-08); the run again on the rewrites the work
merges is below the table. It chooses each root's storage from the
analysis phase's in-place marks; the commits eca48b419 (check run
147224716683) and 124858d43 (check run 147218792701), which chose it by
today's lowering's walk of the checked statements, gave the same numbers in
every row. A program is a source bundle or a graph entry;
every one compiled, none refused. Halo-wf is at the commit
`measure/compiler-compare` pins; Snowghost-wf is its main (d807aa783),
which the compiler now accepts, so its functions are compared (the question
`snowghost-coverage`); Firn-wf is at 97b419016, the commit
`.github/measure-programs.pin` names, and at its main, ddc6b555d, whose
counts are the same. `--par`, grain off is `--par --par-call-grain off`.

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
| Halo-wf | `--par`, grain off | 5 | 5,645 | 796 | 4,849 | 0 | 0 |
| Snowghost-wf | plain | 26 | 11,020 | 1,964 | 9,056 | 0 | 0 |
| Snowghost-wf | `--par` | 26 | 11,573 | 2,243 | 9,330 | 0 | 0 |
| Snowghost-wf | `--par`, grain off | 26 | 11,573 | 2,243 | 9,330 | 0 | 0 |
| Firn-wf, each commit | plain | 1 | 3,009 | 471 | 2,538 | 0 | 0 |
| Firn-wf, each commit | `--par` | 1 | 3,128 | 546 | 2,582 | 0 | 0 |
| Firn-wf, each commit | `--par`, grain off | 1 | 3,128 | 546 | 2,582 | 0 | 0 |

`UndefinedValueSlots` is the one normalization admitted, and the only one
any function needed. The criterion holds: no function failed or was not
rewritten in any corpus or mode.

The survey ran again on the commit 30af9c326 (workflow run 48044277032,
check run 147401267088), whose rewrites are those of the commit the work
merges, after the two fixes of the section on defects outside the surveyed
corpus below. Every row but apps/firn's, which main had deleted, gave the
numbers above, and no program was refused.

Before the last constructs were ported (the commit 27c57252f, check run
147073730952), the survey had no failed function and these not rewritten,
each a construct, not a category: range splits whose indexed families calls
update (conformance 8, programs 8, Halo-wf 5, Snowghost-wf 7, under
`--par`), and splits inside splits with indexed families (programs 2,
apps/firn 1, Snowghost-wf 7), with the helpers their lowering synthesized.

### Firn-wf

Building Firn-wf's firn-test (`firn/modules.wfg`, the program the
measurements `firn-build` and `firn-bytes` build) with a compiler with debug
assertions stopped at `connection_events.input_take`, so the survey took
Firn-wf in. At the commit ec3799352 (check run 147208903216) 11 of its
functions failed in each of its six rows, each at an instruction of a block,
and every other row was as in the table above. The example the survey gives
is `input_take`, at block 5, which returns from inside an atomic statement:
today's lowering projects there the place of a field the return releases,
and the rewrites gave up the statement's objects first. After the fix none
of the 11 fails.

The cause was a defect of the rewrites, not a category. Today's lowering
finds the places an exit releases and only then gives up the atomic
statements the exit leaves, on every exit: a return, a loop exit, a value
initializer's `give` and a propagation's `Err` block
(`compiler/src/lowering/builder.rs`). The expanding step gave them up
before the releases on every exit but a propagation, which shows only where
a release needs a projection, as `input_take`'s release of a field of its
cancellation watch does. Moving the step after the releases (the commit
938a2b370) showed a second defect: where the statement holds a lazily
taken group, giving it up tests the group's taken word and splits the
exit's block, and the representing step put the releases on the edge of the
block they are in, which ends in that test, and stopped. Of the gate's
parts built with debug assertions, the corpus walks 1/3 to 3/3, corpus
rest, unit 3/4 and the sanitizer parts 2/3 and 3/3 failed on 938a2b370, and
every part passed with the fix (124858d43 and eca48b419, below). Today's
lowering keeps the lowered releases aside across the tests and gives them
to the exit's own edge. The expanding step now records the block that ends
each such exit (`Layout::exits`, `compiler/src/lowering/rewrite/expand/mod.rs`),
and the representing step gives that edge the releases.

Two tests in `compiler/src/lowering/rewrite/tests.rs` hold the fix:
`returns_from_an_atomic_block_over_two_objects_compare_equal_with_todays_lowering`
copies `input_take` and failed on ec3799352 at the survey's place, and
`an_exit_through_a_lazily_taken_group_releases_on_its_edge_as_todays_lowering`
failed with the first fix alone (`settle is not rewritten`, the representing
step's check of the exit's terminator).

### The gate's builds, with the stop

The commits 124858d43 and eca48b419, `tmp-debug-comparison.yml` runs
47989730890 and 47991544425: the gate's unit parts 1/4 to 4/4 and corpus
parts walk-1/3 to walk-3/3, receipts and rest, and the conformance run
cases built under AddressSanitizer (`OnWithCallGrain`) in three parts, all
passed with every build stopping at a disagreement. The gate and
`sanitizers.yml` on the revision to merge are the record of that revision.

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

### The control of the storage choice

Until the commit feaa748b0, the representing step, the byte probe and the
overlap groups chose which roots keep a slot by today's lowering's own walk
of the checked statements, so the comparison could not find a wrong choice:
both sides read the same walk. Since then the choice is read from the
analysis phase's in-place marks (`storage.rs`). The commit 091421311 marks
every plain binding read in place, so roots today's lowering holds as values
get slots; the commit 6de188dd0 reverts it. On the control, fast run
47997857677:

- `lowering::rewrite::tests::ordinary_statements_and_loops_compare_equal_with_todays_lowering`
  failed: `helper: block 0 instruction 0: lowering gives Define { ...
  Constant(...) }, the rewrites give Define { ... AddressOf { value:
  IrValueId(0), ... } }`.
- `conformance/par2-pos-indexed-add-wrap` failed: `whitefootc: lowering
  failure in Lowering`, `the rewrites from the analysis phase disagree with
  the lowering: main: failed: block 0 instruction 1: ...`.
- `programs::runs::a_run_of_store_backed_runs_is_a_block_pool` failed:
  `CompilationFailure { stage: Lowering, ... pool_take: failed: block 0
  instruction 3: ...`.

On the revert, fast run 47997853561, all three passed.

### Defects outside the surveyed corpus

The tests of `compiler/src/driver/tests/lowering_corners.rs` compile
accepted programs whose forms the corpus combines rarely or not at all,
under each of the six overlap lowerings `whitefootc` selects, with the stop
on. Two defects of the rewrites showed only there: no surveyed program has
either combination, since the survey found no failed function.

1. A bound spawn still pending at a split loop. Today's lowering puts a
   bound spawn's binding among the bound ones only where the checker's plan
   awaits its context (`await_context`,
   `compiler/src/lowering/builder/contexts.rs`), and a range split captures
   from those. The expanding step took every binding in scope as a capture,
   the pending one included, which has no content at the split, so the
   representing step stopped. On the commit 4242f5e78, fast run
   48037559221, `a_counted_reduction_while_a_bound_spawn_is_pending_compiles_in_every_mode`
   and `reductions_beside_pending_spawns_and_atomic_statements_and_stepped_byte_walks_compile_in_every_mode`
   failed in the five `--par` lowerings: `summed: not rewritten: a step met
   a shape its phase does not have`. The commit 93770fb5d has the binding
   enter a split's scope from the statement before which the plan awaits it
   (`scope_at`, `compiler/src/lowering/rewrite/expand/chunks.rs`); both
   passed (fast run 48037551601).
2. The order the helpers are filed in. Today's lowering reserves each
   helper it synthesizes, a split's splitter and chunk, a guard function, a
   context wrapper and a wake callback, where it lowers the statement that
   needs it, so their ordinals and names follow statement order. The
   representing step reserved a context wrapper and a wake callback as it
   met them, before the completing step reserved the guard functions and
   the splitters and chunks of earlier statements. On the commit 5b779218e,
   fast run 48043337682, in the five `--par` lowerings:
   - `a_split_loop_followed_by_a_spawn_compiles_in_every_mode` failed at
     `split_then_spawn: block 0 instruction 3`: today's lowering gives
     `LoopSplit { splitter: 72, chunk: 73, .. }`, the rewrites `splitter:
     73, chunk: 74`, and `two_split_loops_each_beside_a_pending_spawn_in_sequence_compile_in_every_mode`
     at `in_sequence: block 0 instruction 5` in the same way;
   - `a_wake_callback_after_a_split_and_a_wrapper_after_a_guard_function_compile_in_every_mode`
     failed under `On` and the budget-off control at `split_then_watch:
     block 0 instruction 4` (`splitter: 77` against `78`: the wake callback
     was filed before the split's helpers), and under the three other
     lowerings at the program's actualization lines
     (`_par_cond_guard_then_spawn.0` against `.1`: the context wrapper was
     filed before the guard function).

   The commit 80d3e5962 holds every such helper until the completing step
   and files them in statement order among the splits' helpers
   (`PendingHelper`, `compiler/src/lowering/rewrite/represent.rs`). The
   control 8af52ab83 undoes it and keeps only `guard_then_spawn` in the
   last test's program, and the commit 86f111757 reverts it. On the control,
   fast run 48043342157, the test failed at `guard_then_spawn: block 0
   instruction 0` (`Call { function: 72, .. }` against `73`) under `On` and
   the budget-off control and at the actualization lines under the other
   three, so each of the test's two parts fails on its own. The three tests
   passed on 80d3e5962 (fast run 48041821061) and on every later head.

### The compile time of a build with debug assertions

Every compiler with debug assertions, the gate-profile compilers the
measurements build and downstream projects use included, now rewrites and
compares each program it lowers. When the owner chose that (the question
`comparison-in-debug-builds`), its cost was an estimate, not measured: of the
order of today's lowering, a few in a hundred of the front end. No criterion
was fixed before the run below, so it is a measurement on a given day, not
a test of a prediction.

The measurement `firn-build` on the commit 975714f48 against its base
5d8c5eb7b, both compilers of the gate profile (`target/gate/whitefootc`,
`.github/measure-build-cache.sh`), on four CPUs, six rounds a side. The
program is Firn-wf's firn-test, built `--par --par-call-grain off`. Two
scenarios, each its own request:

- `cold-build` (run 48021429948, 2026-12-08): the whole program from
  nothing;
- `edit-function-body` (run 48016114906, 2026-12-08): the program rebuilt
  from the cache of a build from nothing, after an edit of the body of a
  function many others call.

Medians in seconds, and the interval the engine gives for the ratio to the
base, in hundredths off 1:

| Scenario | Metric | Base | Twin | Candidate | Candidate over base | Twin over base |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `cold-build` | `wall` | 113.03 | 113.25 | 115.30 | +1.39 to +2.32, higher | -0.32 to +0.74 |
| `cold-build` | `front_end` | 55.04 | 55.09 | 57.14 | +3.18 to +4.26 | -0.38 to +0.57 |
| `cold-build` | `clang` | 57.69 | 57.74 | 57.74 | -0.32 to +0.46 | -0.27 to +1.40 |
| `cold-build` | `link` | 0.077 | 0.077 | 0.077 | -1.68 to +2.78 | -1.56 to +0.93 |
| `edit-function-body` | `wall` | 82.58 | 82.75 | 84.46 | +1.98 to +2.57, higher | -0.22 to +0.51 |
| `edit-function-body` | `front_end` | 28.44 | 28.55 | 30.39 | +5.71 to +7.23 | -0.27 to +1.17 |
| `edit-function-body` | `clang` | 53.85 | 53.87 | 53.71 | -0.51 to +0.26 | -0.30 to +0.33 |
| `edit-function-body` | `link` | 0.077 | 0.077 | 0.077 | -1.42 to +2.23 | -0.91 to +1.18 |

So, at the medians, the change adds 2.1 s to the front end of a build from
nothing and 1.95 s to the rebuild's, and clang's time does not move: 3.8 in
a hundred of the front end and 2.0 of the whole build from nothing, 6.9 of
the front end and 2.3 of the whole rebuild. Why the rebuild's share of the
front end is larger is a guess: it checks fewer functions again while it
lowers as many. The generated code is the same (the fragments clang compiles take the same
time). Every candidate build of firn-test was also a comparison with the
stop on, so none of its functions disagreed.

That the added time is the rewrites and the comparison is read from the
diff, not measured apart: in a build the change adds them
(`lower_selected`, `compiler/src/driver.rs`, which builds each function's
analysis phase again through `ProgramAnalysis`,
`compiler/src/lowering/rewrite/mod.rs`, reading no cache), the in-place mark
the analysis phase's builder sets, and no other work. The first request,
`scenarios=cold-build,edit-function-body` on one CPU (run 48000632393), did
not finish its six rounds within the slice's hour and was cancelled.

The rewrites and the comparison run until #527, which makes the rewrites the
one path and removes today's lowering and the comparator.
