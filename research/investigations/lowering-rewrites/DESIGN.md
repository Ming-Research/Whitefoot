# Rewrites from the analysis phase, compared with today's lowering

## Question

Item #526 (C1b of #451) writes the rewrite steps of #451's conclusion 4.5,
which take a function's analysis phase (`compiler/src/ir/analysis.rs`) to
the run phase the backend reads. Today's lowering (`compiler/src/lowering/`)
stayed the path that generated code until #527 (the last section). The
question is whether the rewrites give the same run-phase IR as today's
lowering for every function that is lowered, and, where they cannot, which
deliberate differences remain and why.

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
and its count per program and mode. #527 removed the one difference
admitted, by numbering values (the last section).

### Undefined value slots

- What it removes: value ids that no parameter or instruction defines and
  nothing uses, together with their types.
- Cause: the rewrites never renumber (#451 4.1, the convention of today's
  block-parameter passes), and the analysis phase holds ids for contents and
  proof instructions that no run-phase instruction defines.
- Why it is counted: the backend walks every slot's type
  (`backend/emitter.rs` `value_types()`), so the slots can change what is
  emitted.
- How #527 resolved it: a numbering step compacts the ids on both paths
  (the last section), and the normalization went with the comparator.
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
numbers above, and no program was refused. It ran again on the commit
cd06ed72f (workflow run 48116468718, check run 147655117932), the commit
fae474808 with the temporary workflow, after the ports of the section on
the give-ups below; the compiler of the commit the work merges differs from
it only in a test. Every row gave the numbers above, at the same commits of
Halo-wf, Snowghost-wf and Firn-wf, and no program was refused.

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
on. Three defects of the rewrites showed only there: no surveyed program has
any of the combinations, since the survey found no failed function. The
third led to reading every give-up of the rewrites against today's lowering
(the next section), which found more.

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
3. A guarded call beside an atomic statement. Today's lowering forms a
   guard function for a conditional call outside every atomic block,
   whatever else the function holds, and none inside one. The expanding
   step gave up on any function that had both a guarded call and an atomic
   statement. On the commit e781213b8, fast run 48049123421,
   `guarded_calls_beside_atomic_statements_compile_in_every_mode` failed in
   the five `--par` lowerings: `guarded_then_atomic: not rewritten:
   unsupported: an atomic statement beside a guarded call`. The guard
   expansion already told a call inside an atomic block from one outside,
   so the commit b6c1c1087 only removes the give-up; the test, whose program
   also orders guard functions and wake callbacks both ways and all four
   helper kinds in reverse, passed there and on every later head (fast run
   48112052667 on b9a21007a among them).

### The give-ups, read against today's lowering

A rewrite step that meets a construct it was not taught returns
`RewriteFailure::Unsupported` (`compiler/src/lowering/rewrite/mod.rs`), and a
compiler with debug assertions then stops the build. The survey shows that
no surveyed program reaches one; it cannot show that no accepted program
does, and the third defect above did. So every such return was read against
what today's lowering does with the source that would reach it, and each
falls in one of three classes:

- ported: today's lowering lowers that source, so the give-up was a gap of
  the rewrites. Each is gone, with a witness, an accepted program that fails
  before the port and passes after it.
- refused by both: today's lowering returns `InvalidCheckedProgram` on the
  same shape, so both lowerings stop.
- not reached: the checker, the analysis phase or an earlier step never
  gives the shape, for the reason given. These rest on reading, not on a
  run; "guess" marks a link that was inferred and not read.

The give-ups ported, beside the third defect above:

| Give-up | Today's lowering | Witness | Red before the port | Port |
| --- | --- | --- | --- | --- |
| a block-end await after an exit (`expand/contexts.rs`) | emits no await where the plan joins a bound spawn at a block's end that control never reaches | `lowering::rewrite::tests::a_spawn_whose_block_never_reaches_its_end_compares_equal_with_todays_lowering` | the control f13a4c109, the fix taken back on the work's head, fast run 48118826755: `spin is not rewritten: Unsupported("a block-end await after an exit")` | 7cfddee9d |
| a split with an indexed family below a payload (`expand/chunks.rs`); a reduction whose accumulator is kept in a slot, which the rewrites split | declines both splits, lowers the loop in place and notes the decline in the ledger | `a_reduction_whose_accumulator_is_borrowed_after_the_loop_compiles_in_every_mode` | 01786a161, fast run 48110057275; it passed on the port, fast run 48110074431 | 9d6c410cf |
| the entries of a key set a map holds, borrowed through a second reference to the map (`expand/atomic.rs`, `held_entries`; the two give-ups of that text in `represent/places.rs` and `represent/atomic.rs` are others, in the last table) | judges the borrow's write from the places it may write | `key_set_entries_borrowed_through_a_second_reference_to_a_held_map_compile_in_every_mode` | 9d6c410cf, fast run 48110074431; it passed on b9a21007a, whose compiler is 0ff424678's but for the tests, fast run 48112052667 | 0ff424678 |
| a split loop no iteration completes (`expand/chunks.rs`) | splits a counted loop whose body neither falls through nor continues, and lists no counted range for it | `a_split_loop_no_iteration_of_which_completes_compiles_in_every_mode` | caf7162eb, fast run 48116499320 | fae474808 |
| a reference into a block a leaf copies (`represent/indexed.rs`) | reaches storage a reference names below the block by the steps between them and then the place's own | `a_measure_read_through_a_reference_below_a_copied_block_compiles_in_every_mode` | the witness on caf7162eb, the commit ba958a2d2, fast run 48118056656: `measured: not rewritten: unsupported: a reference into a block a leaf copies` in the five `--par` lowerings | fae474808 |

The witness of the block-end await is a rewrite test, not a corner test:
the backend sizes a context's result slot only from an await, so it cannot
build a bound spawn that is never awaited (01786a161), and the comparison
does not reach the backend. The control e2ba0783f puts back a give-up where
the accumulator decline stands; the corner test then fails in the five
`--par` lowerings at `summed: not rewritten: unsupported: a reduction whose
accumulator is kept in a slot`, so its program reaches that decline. The
witness of the payload decline went: a payload place needs a current match
of its variant [REF-1], which a write below the payload ends, so a loop
whose family's path steps below a payload matches its enum in each
iteration, and that read of the family's owner denies the split [PAR-2].
With the give-up put back (the control 7654f56ce, fast run 48112059093) the
witness passed, so it went. Two other witnesses went because they reached
nothing either, a read through an alias deeper than its block and a call
family below a payload of its block: each passed with its give-up in place
(fast run 48112052667); reading the permission, their loops are denied a
split too (guess). A first witness of a reference below a copied block
passed before the port too (fast run 48116499320): its run was in a `Box`,
whose content is the block a leaf copies, below the reference.

The rewrites took a tag-only enum value as a wake test's operand in
194250bb2 and gave it back in 01786a161: a construct is not an atom
[GRAM-5, GRAM-9], so no guard compares a field with one, and its give-up is
in the last table.

The give-ups that stay, with the reason each is never reached, or with the
shape today's lowering refuses as well:

| Give-up | Where | Class | Ground |
| --- | --- | --- | --- |
| a holder whose path is not an address | `represent.rs` | not reached | a reference-mode holder's value is an address for every nominal kind (`lower_borrow_mode_type`, `builder.rs`), an atomic hold is one (`represent/atomic.rs`), and a range or run holder is read through its descriptor first (`range_base`) |
| a release of storage; a move of storage (two); a write to storage | `represent.rs` | not reached | a base not owned by the function is a reference parameter's referent, a reference variable's or a named constant; the first two are holders, reached through `Referent` (`binding_parts`, `semantic/analysis_form/roots.rs`); a release and a move name an owned local (`CheckedDrop` is built for own-mode locals only, `semantic/check/control.rs`); and a const is never moved or set, nor written by a row [EFF-1, EFF-5] |
| a release of a value's part through its address | `represent.rs` | not reached (guess) | the root a release takes fields from is a content or a loaded value, never an address |
| a path below a root held as a value (three) | `represent.rs`, `represent/places.rs` | not reached | a root held as a value is reached only by accesses not in place, whose steps are fields, payloads, `Box` content and element reads of an `Array` or window (`analysis_form/expressions.rs`, `statements.rs`); a run in a `Box` needs its content, which is in place |
| a move below a reference | `represent.rs` | not reached | a projection that consumes its root is built only for an owned root (`check/expressions.rs`), and a move out of a `Box` carries its cleanup and is lowered apart |
| a Box move's cleanup below a measure or a subscript | `represent.rs` | not reached | a move's cleanup path has only field and `Box` content steps (`check/expressions/places.rs`) |
| a call that writes a root held as a value (two) | `represent.rs` | not reached (guess for the write places) | a root a call writes is the base of an in-place borrow, a holder's origin, or a target an atomic statement holds; the first is kept in a slot and the others are not owned |
| a projection of a value by a payload, index or measure | `represent.rs` | not reached | the analysis phase projects a value only by a field or `Box` content (`analysis_form/expressions.rs`), and no expansion adds a projection |
| a split loop that carries a value | `represent.rs` | not reached (guess) | [PAR-2] lets a permitted loop carry one value, its accumulator, and denies a write of any other binding from before the loop |
| a borrow of a value | `represent.rs` | not reached | a borrow with no steps comes only from an in-place borrow of an owned root, and a holder's has `Referent` |
| a place below a root not kept in a slot (two) | `represent/places.rs` | not reached; refused by both for a borrowing match on a scrutinee that is not a place | non-holder borrows and writes through this path are in place; on that match today's lowering returns `InvalidCheckedProgram` (`lower_borrowed_place_address`, `builder/storage.rs`) |
| storage a local reference names; a reference parameter not passed as an address | `represent/places.rs` | not reached | every reference parameter and reference variable is a holder, so no place has its storage as a base |
| a page, range, all-segments, index or other place step | `represent/places.rs` | not reached (guess) | a range step is only a range formation's last, a selection is taken where a run is selected, and a map's index before this projection |
| what a selection names | `represent/places.rs` | not reached (guess) | a measure of a selection is read through its range first |
| the entries of a key set a map holds (two) | `represent/places.rs`, `represent/atomic.rs` | not reached (guess) | the checker types a borrow of a map by a key set as `Entries`, and a map's value is never `Entries` |
| a path below a range element | `represent/places.rs` | not reached; refused by both for a borrow of a whole range | today's lowering returns `InvalidCheckedProgram` on that borrow (`builder/storage.rs`) |
| a target handle that is not an address | `represent/atomic.rs` | refused by both | today's lowering returns `InvalidCheckedProgram` there (`builder/atomic.rs`); the checker builds a handle as a place borrow |
| a reduction with no identity | `complete.rs` | not reached | every combine [PAR-2] admits has an identity at every integer width and for `Bool` (`integer_combine`, `boolean_combine`, `semantic/loop_permission.rs`; `identity`, `builder/split.rs`); today's lowering would decline the split instead |
| a guarded call no arm continues from; a guarded call's condition; a guarded call's arm (two) | `expand/guards.rs` | not reached | a guarded call is a `Bool` match with two arms, one holding only the call (`conditional_call`), which the analysis phase builds as two arm blocks and a join with drop-free jumps, its scrutinee evaluated in the entry block |
| blocks of a body or an arm; blocks of a statement (three) | `expand/mod.rs`, `expand/contexts.rs`, `expand/atomic.rs` | not reached | only branches, propagations, counted loops and joins allocate blocks in the analysis phase, never an expression |
| an indexed family's run that resolves to several places | `expand/chunks.rs` | not reached; refused by both | [PAR-2]'s permission needs one resolved place (`semantic/loop_permission.rs`), and today's lowering returns `InvalidCheckedProgram` there |
| an indexed family's run below an element or a payload | `expand/chunks.rs` | not reached | a family's root is cut before its first subscript, and a payload root is declined before this |
| an indexed family below a payload of its block; an argument below a payload of a leaf's block | `expand/chunks.rs`, `represent/indexed.rs` | refused by both | today's lowering returns `InvalidCheckedProgram` for a block's fields that step below a payload (`builder/split.rs`); the second needs the first's shape |
| a split loop whose exit joins; an edge out of a split loop; an atomic statement in a split loop | `expand/chunks.rs` | not reached | [PAR-2] denies a loop with an atomic statement, a return, a break out of it or a continue to an enclosing loop, so its exit has one edge in |
| a value from before a split loop | `expand/chunks.rs` | not reached (guess) | the analysis phase reads roots through places and carries contents as header parameters; only the upper endpoint is evaluated before the loop |
| a wake test of a constructed value | `expand/atomic.rs` | not reached | the rewrites evaluate a constant and a captured scalar binding; today's wake derivation also takes a tag-only enum construction, but a construct is not an atom [GRAM-5, GRAM-9], so no guard compares with one |
| an indexed family's run (three) | `represent/indexed.rs` | not reached; refused by both | [PAR-2] admits a buffer, an array or a window as a run, and today's lowering returns `InvalidCheckedProgram` on any other |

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

The comparison ran until #527, which made the rewrites the one path and
removed today's lowering and the comparator.

## #527: generation switched to the rewrites

Item #527 (C1c of #451) makes the rewrites the path that generates code,
deletes today's lowering and the comparator, and takes out the records that
repeat an instruction's source (`IrSourceCall.origin` and the lowering's
table of call results by `NodePath`). The criteria below were committed
before any measurement this work requests.

### Why a numbering step comes first

The rewrites and today's lowering agree on every function of the survey up
to the numbering of values and the undefined slots (the table above). The
backend reads value ids as they stand: it makes frame slots in id order
(`backend/storage.rs`), orders a split part's parameters by id
(`backend/emitter/dispatch.rs`, a `BTreeSet<IrValueId>`), sizes the transfer
scratch and discovers the reachable types over the type of every id the
values table holds (`backend/emitter.rs`, `backend/emitter/cleanup.rs`), and
names an LLVM value by its id. So emitting the rewrites as they stand would
change images for reasons that are not the code's meaning, and no difference
could be traced to one cause.

The first commit of the work (C1) adds a pass that numbers each function's
values in definition order and drops the ids nothing defines or uses
(`compiler/src/ir/number.rs`), as the last pass of the finish both lowering
paths share. Today's lowering stays the emitted path in C1. With both sides
numbered, the comparator needs no normalization, and the IR the rewrites
give equals today's byte for byte on every function the survey compared. The
switch that follows then changes no byte of any image, and the images of C1
differ from main's only by that numbering.

### Evidence and criteria

1. Identity (E1). A temporary workflow builds the compilers of C1 and of the
   work's head. For every conformance run case, plain and `--par`, and every
   `tests/programs` program, it compares the `--emit-llvm` text of the two,
   and the linked images of a program whose text differs. For the five
   compute kernels, Firn-wf's firn-test and Halo-wf's halo-e2e at the commits
   `.github/measure-programs.pin` names, and Snowghost-wf's entries, plain
   and `--par`, it compares both the LLVM text and the linked image. The
   criterion: every one is byte-identical; a difference is listed and
   explained here one by one, or the work does not merge.
2. Images against main. `firn-bytes` (`scenarios=cold-build`) on C1 and on
   the head gives how many places firn-test's, halo-e2e's and Snowghost's
   LLVM text and linked program differ from main's; C1 and the head must
   read the same counts. Each such difference is the numbering's.
3. Timing of images that differ from main. Where a program's image differs
   from main's, its paired timing on the head is not told slower than the
   base by the engine's interval: `compute-regression` for the five kernels,
   `compiler-compare` for its cells, `compare-firn` for the Firn server if
   firn-test's image differs. A slower reading rejects the numbering as it
   stands; the work then measures why before it changes anything.
4. Front-end time. `firn-build` `scenarios=cold-build` on the head, for
   firn-test, halo-e2e and Snowghost's measured entry, and
   `edit-function-body` for firn-test: `front_end` must not be told higher
   than the base's by the engine's interval. The prediction is that it is
   lower: every compiler measured and released is the `gate` profile with
   debug assertions, which on main lowers each program twice and compares
   the two (+3.8 in a hundred of firn-test's front end, the section above),
   and after the switch lowers it once. A reading told higher rejects the
   switch as it stands, and its profile goes to the owner.
5. Correctness. The gate on the merge head with every expected output
   unchanged, and `sanitizers.yml` and `io-hosts.yml` on the same revision.

### Amendment to criterion 3, added after the first compare-firn reading

The original criterion above would reject the numbering on the first
`set-d16-c1` reading. The repeat on the same images disagreed. In the
first request even the base and its byte-identical twin spent different
numbers of rounds in the low-throughput mode (see Results). Machine
variation is a possible explanation. The cause is unknown.

The architect approved the following amendment for the owner. It was
recorded in ac975134c after those readings and before the third request.
Use the third `compare-firn` reading with `cpus=1 depths=16` for
`set-d16-c1`, `get-d16-c1` and `mset-d16-c1`. Each must finish without
a slowdown. Repeat any inconclusive piece on its own. If that request
also runs out of time, give the owner all its readings for judgment.
Investigate any measured slowdown by the method of `research/README.md`
and take it to the owner with all the readings.

### Snowghost's measured entry

`renderer/modules.wfg` of Snowghost-wf has no one renderer executable: its
entries are oracles and table tools. The build measurements take
`layout_oracle` (`pkg::oracle::layout::run`), the entry whose module reaches
the most of the graph: layout, its text, style, the CSS modules, the DOM,
fonts and the page oracle. It has no edits, so a request for it names
`cold-check`, `cold-build` or `none`.

Fit, against decision firn-too-long-is-one-and-a-half-times-the-longest-requested-slice
(a first slice may take at most 2,200 s;
since replaced by decision firn-build-runs-in-slices-within-three-hours): the temporary workflow on
c56472100 (run 48525653558, job 149079570960, a hosted four-CPU runner)
built the gate compiler in 117 s, built `layout_oracle` from nothing in 64 s
and checked it from nothing in 25 s, so 18 builds and both compilers come to
about 1,390 s there. On the NUC the first `cold-check` request (on
a28c9d5c2, measure run 48531709696) took 893 s for its slice with the
compilers kept, each check 41.7 s, 1.67 times the hosted runner's; at that
ratio a `cold-build` slice is about 18 × 107 s plus the compilers, near
2,100 s, inside the line but close to it. The first `cold-build` request
gives the slice's measured minutes. The request ran the candidate's
`.github/measure-firn.py`, which knows `snowghost`, so the measurement reads
its scripts from the commit measured and the instrument needs no merge to
main of its own first.

The `cold-check` reading itself, C1 against main: 41.709 s over 41.654 s,
-0.52 to +0.31 in a hundred, inside the 1-in-a-hundred resolution; the check
does not lower, so the numbering moves nothing there.

### Results

- The debug comparison on C1 and C2. With both sides numbered and the
  comparison requiring equal functions, the temporary workflow's corpus
  parts and sanitized conformance cases passed on C1 (47c2202c4, run
  48523070149, today's lowering emitted) and on C2 (c56472100, run
  48525653558, the rewrites emitted): no function of either differed.
  The unit tests that failed on C2 read the walk's own construction
  (chunk construction counts, and a removed capture's undefined value
  slot); f3a037b61 and 5d5e5eaaf say what each now reads.
- Images of C1 against main (`firn-bytes` `scenarios=cold-build` on
  a28c9d5c2, which is C1 with main merged in; runs 48525678831 and
  48527904813): firn-test's LLVM text is 113,323 bytes shorter (32,620,294
  against 32,733,617; value names are shorter once the undefined ids are
  gone) and differs in 30,408,523 places; its linked program has the same
  4,157,720 bytes and differs in 499,878. halo-e2e's text is 52,536 bytes
  shorter and its program, of the same 1,824,656 bytes, differs in 3,900.
  The twins read 0 for both. These differences are the numbering's alone:
  C1 changes nothing else the backend reads.
- Identity (criterion 1). The comparison used a28c9d5c2, C1 with main at
  358b6a11a. The trees under `compiler/`, `lib/` and `runtime/` on main
  were unchanged from there through edd13ac61. The temporary workflow
  compared that C1 build with 346383d1a (run 48545431348) and again with
  02b26dbf0 (run 48581363071). Every one of the 2,018 LLVM texts of the
  corpus (1,009 conformance run cases and `tests/programs` programs, plain
  and `--par`), the LLVM text and image of the five compute kernels (20),
  of firn-test (4, plain and `--par --par-call-grain off`), of halo-e2e
  (4) and of Snowghost's 26 entries (104) is byte-identical. The criterion
  holds with no difference to explain.
- Images against main (criterion 2), `firn-bytes` `scenarios=cold-build`
  on 346383d1a (runs 48545505291, 48556143476, 48554580519): firn-test reads
  30,408,523 and 499,878 places, and halo-e2e's text is 52,536 bytes
  shorter with 3,900 places of its program, the counts C1 read. Snowghost's
  layout oracle, not read on C1, has a text 60,127 bytes shorter
  (28,519,942 against 28,580,069) differing in 24,515,064 places, and a
  program of the same 2,433,456 bytes differing in 100,482; the identity
  above makes them C1's too. Every difference from main is the numbering's.
- Front end (criterion 4), `firn-build` on 346383d1a against main
  (385b48b17), 6 rounds each: `cold-build` `front_end` of firn-test 56.06
  against 56.78 s, -2.16 to -0.51 in a hundred (run 48558910410; `wall`
  told lower, -1.28 to -0.14); of halo-e2e 29.20 against 29.61 s, -2.43 to
  -0.94 (run 48566073750; `wall` lower, -1.39 to -0.33); of Snowghost
  53.08 against 53.44 s, -0.91 to +0.83 (run 48570880162; `wall` within 1
  in a hundred); firn-test's `edit-function-body` `front_end` 29.28
  against 29.97 s, -3.61 to -0.11 (run 48548885542; `wall` -1.49 to +0.01,
  not told apart when the time ran out). No front end is told higher, so
  the criterion holds. The prediction held for firn-test and halo-e2e and
  was not told apart for Snowghost, and the saving is less than the 3.8 in
  a hundred the rewrites and the comparison added in #526: generation now
  pays for the rewrites in place of the walk, and what they cost beyond the
  walk is not measured here (guess).
- Timing of images that differ from main (criterion 3). The five compute
  kernels' images, plain and `--par`, are byte-identical to main's: their
  LLVM texts differ only in value names (the temporary workflow on
  02b26dbf0, run 48581363071, 10 images identical and 10 texts different).
  So `compute-regression` times identical images and criterion 3 does not
  reach them. Its first reading on 346383d1a (runs 48557048437,
  48570510006, 48577728946) told `mandelbrot-w1` higher, +0.05 to +1.00 in
  a hundred, left `fir-w1` without a conclusion and `quadrature-w4` ended
  for time, with the other 12 pieces within 2 in a hundred; on 02b26dbf0
  the three kernels again (runs 48585031782, 48587968912) read all 9
  pieces within 2 in a hundred. `compiler-compare` on 346383d1a (runs
  48547712673 to 48578882310): 22 of its 23 pieces within 2 in a hundred,
  `remove-insert-1000000` lower; whether its programs' images differ from
  main's was not checked.
- Firn's ordinary build differs from main's as reported under criterion 2.
  The server timing uses `--full-lto` (`measure/compare-firn`). The byte
  counts above describe the ordinary build only. The default request
  includes a two-server-CPU configuration and stopped before timing on the
  NUC (run 48557586411, too few physical cores). With `cpus=1` on 02b26dbf0 (runs
  48581385903, 48585577803, 48588207158, 48590430709), `get-d1-c1`,
  `mset-d1-c1` and `set-d1-c1` read within 2 in a hundred; `set-d16-c1`
  was told lower, 1,200,460 against 1,216,796 requests/s, -7.63 to -0.53
  in a hundred over 24 rounds; `get-d16-c1` and `mset-d16-c1` ended for
  time (-4.57 to +2.73 and -8.38 to +7.65). The depth-16 readings fall in
  two modes about 8 in a hundred apart (near 1.21 and 1.12 million
  requests/s for `set`) on every side: the low mode came in 2 of the
  base's 24 rounds of `set-d16-c1`, 6 of the twin's and 10 of the
  candidate's. Asked again for the two depth-16 pieces on 65e9b62e2,
  whose image is 02b26dbf0's (runs 48593219238, 48595172918, 48596773596),
  `set-d16-c1` read within 2 in a hundred, -1.03 to +0.15 over 24 rounds,
  and `get-d16-c1` within, -1.37 to +0.52; the low mode of `set-d16-c1`
  came in 4, 4 and 2 of the base's, the twin's and the candidate's rounds.
  The amendment covers one server CPU. The third request
  (`cpus=1 depths=16` on ac975134c, whose image is 02b26dbf0's; runs
  48603397064, 48606097139, 48608287759): `set-d16-c1` within 2 in a
  hundred, 1,204,623 against 1,206,284 requests/s, -1.20 to +1.72 over 24
  rounds, its low mode in 5 of the base's rounds, 6 of the twin's and 5 of
  the candidate's; `get-d16-c1` within, -1.65 to +1.19 over 24 rounds;
  `mset-d16-c1` ended for time after 12 rounds, 323,746 against 328,989
  requests/s, -3.69 to +2.14 (the twin -5.47 to +4.34), without a
  conclusion. Asked alone (`cpus=1 depths=16 tests=mset` on a943dbfa3, runs
  48610626603, 48612883076, 48614694098, 48617137561), it ran 48 rounds
  until the hour ran out: 332,570 against 330,149 requests/s, -2.51 to
  +2.08 (the twin -1.67 to +1.60), not told apart, the engine estimating 72
  rounds more. Its low mode, below 310,000 requests/s, came in 5 of the
  base's rounds, 7 of the twin's and 3 of the candidate's.
- After the review of the run phase's sources. Each instruction now takes
  the node of the instruction it rewrites, stores, releases, moved offsets
  and the instructions a split inserts included, and pruning a chunk's
  captures drops the sources of the reconstructions it removes. Only overlap
  selection and the allocation diagnostic read these sources, and both
  read calls, whose sites were already kept, so no emitted byte should move.
  The temporary workflow compared 361f86690, whose compiler tree is
  93c0b75b3's (main at 8ca18f0b3 merged in), with 9633bbe10, C1 merged with
  the same main (run 50505103371): the 2,026 corpus LLVM texts, the kernels'
  20 comparisons, firn-test's 6 (three modes, text and image), halo-e2e's 4
  and Snowghost's 104 are byte-identical. Main changed nothing under
  `compiler/`, `lib/` and `runtime/` from 8ca18f0b3 to a6accf207. The front
  end was read again: on eb54148fe against main at 6a840c081, firn-test
  56.16 against 56.60 s, -1.31 to -0.54 in a hundred (run 48998098701;
  `wall` lower, -0.50 to -0.03), and halo-e2e 29.34 against 29.67 s, -1.44
  to -1.06 (run 49012782050; `wall` lower, -0.94 to -0.47). Snowghost's
  request on that commit stopped while preparing the base, whose compiler
  build found the host's check lock held by another command (run
  49034830563); on 93c0b75b3 against main at 8ca18f0b3 it read 51.82
  against 52.42 s, -1.47 to +0.93 (run 50505449372; `wall` within 1 in a
  hundred). No front end is told higher, so criterion 4 still holds.
  Firn's and Halo's readings come before main at 8ca18f0b3 was merged,
  which changed the checker on both sides, and were not repeated after it.

### Decision on Firn's depth-16 throughput

The engine placed `set` and `get` within 2% on the third request. It
reached no conclusion for `mset` on that request or the separate repeat.
Pooling their 12 and 48 rounds was a follow-up calculation made after
both requests timed out. Both used the same images and base. The 95%
interval for the median of the paired round ratios, computed from binomial
order statistics, reproduces the engine's intervals for each request
separately. Over the combined 60 rounds it gives −1.87% to +1.71% for the
candidate and −1.63% to +1.76% for the twin.

After reviewing all the readings, the architect accepted `mset` for the
owner under the amendment to criterion 3. No request detected a slowdown
for `mset`, and both pooled intervals lie within 2%. This judgment applies
to this comparison on one server CPU. The pooled intervals are supporting
evidence only. The engine's sequential result for `mset` remains inconclusive.

### Tests after the comparator

The comparison tests of `lowering/rewrite/tests.rs` fell in two classes.

- Guards of defects #526 fixed, rewritten to assert the property the fix
  established, each shown red through `run_tests` on a control commit
  that undoes the fix: an atomic block over two objects whose returns
  release before the objects are given up
  (`returns_from_an_atomic_block_over_two_objects_release_before_giving_them_up`);
  an exit through a lazily taken group whose releases sit on the exit's own
  edge (`an_exit_through_a_lazily_taken_group_releases_on_its_edge`); a
  bound spawn in a block control never leaves, never awaited
  (`a_spawn_whose_block_never_reaches_its_end_is_never_awaited`); and roots
  that keep no slot when every access takes their value
  (`ordinary_statements_and_loops_keep_every_root_as_a_value`). The order
  in which a function's helpers are numbered, which the sort of
  `source_calls` and the comparison had held, has its own test
  (`helpers_are_numbered_in_the_order_of_their_statements`), red on two
  controls: every helper filed before the loop splits, and the helpers in
  reverse order.
- The other 38 all call `assert_rewritten`. They include 35 tests with
  `rewritten` in their names and three that also check read-only captures
  before a join, read-only parameters past a take, and the synthesis of
  guard and split helpers. Each input is checked once for the six rewrites
  in `lowering::tests::OVERLAP_MODES`, shared with the driver corner tests.
  Each rewrite must provide the named functions and carry a recursion
  budget exactly when overlap is enabled. Debug builds validate each
  step. The split and group assertions reuse the result that offers every
  permitted call. Unique step coverage per test was not measured.
