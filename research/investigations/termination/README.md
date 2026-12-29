# Termination and atomic progress

This investigation tests the second step selected in #1219. It studies a
termination contract for ordinary loops and recursive functions, the
propagation of a may-not-return declaration, and finite execution of each
atomic guard evaluation and block execution.

[Step 3](CENSUS.md) counts the edits and open obligations on three corpora.
[Corpus and script probes](corpus-probes.md) separate what the switched
checker can see from observations on the original Firn program.

## Current compiler observations

The [Linux CI run](https://github.com/Ming-Research/Whitefoot/actions/runs/49774017915)
on `2e8a544a0dd1008f2b061d008ac10376052bbb32` passed both
[native probes](https://github.com/Ming-Research/Whitefoot/blob/2e8a544a0dd1008f2b061d008ac10376052bbb32/compiler/tests/programs/heap.rs).
Each probe compiled and linked one program with a bounded control and a
second mode selected by an invocation argument. Both controls returned
status zero under the same process settings as their second modes.

- **R5, a loop in an atomic block.** The witness writes the bound object
  before the loop, giving the target a use under SHARE-2. In the looping
  mode, the test ended the child at the 200 ms observation deadline. Once
  the source enters the empty ordinary loop, no edge leaves it. Under
  SHARE-3 the block therefore never finishes its access to the object. In
  an execution where a second context has begun an unguarded statement on
  the same object and the first context keeps stepping in this loop, the
  premise of WAIT-2 fails. The native probe ran the holder by itself.
- **R6, descent into a fresh child.** The unbounded mode reached the runtime
  heap-exhaustion record under a 1,342,177,280 byte process address-space
  ceiling. The watchdog allowed two seconds for that observation. At each
  recursive transfer, the body replaces the current cell's content with a
  branch and passes its newly allocated left leaf. Given available resources,
  the next activation again starts at a leaf and the same argument applies.
  Each call chooses a proper descendant of the tree after the write. The
  child is absent from that activation's entry tree. `musttail` keeps the
  source transfer from accumulating stack frames.

The active [WAIT-2 and SHARE-2 rules](../../../spec/kernel-spec.md) allow
these forms. R5's timeout is a finite observation. R6 has an external
resource stop in the observed run. Their source arguments describe the
executions without those external stops.

The original R5 sketch left its target unnamed. The first
[R6 probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49772137974)
also chose `grow`, which the active prelude already declares. The probe above
uses `grow_branch` and records the heap outcome first observed in the
[rerun after renaming](https://github.com/Ming-Research/Whitefoot/actions/runs/49773399645).

## Candidate rules

The spellings `decreases` and `diverges` stand for the proposed measure
and signature marker. The rules below describe the second-step candidate.
Examples use current Whitefoot after erasing those annotations.

1. **Ordinary loops.** A measure states one fixed integer expression or
   a fixed-length tuple compared in written lexicographic order. Evaluate
   each component over the iteration's header versions. At every edge
   returning to that header, prove that the tuple in the edge's delivered
   state is strictly smaller than the header tuple. The end of the body
   and every `continue` resolved to that loop are continuing edges. A
   transfer out of the loop owes the obligations of its own destination.
   A counted loop takes finitely many binder values from its captured
   bounds. Its body and calls still need coverage. An ordinary loop with
   no measure is a marking cause. Failure to prove a supplied measure
   rejects at the failed obligation, including in a marked function.
2. **Recursion.** A recursive edge is an actual transfer whose caller and
   callee are in the same cyclic component of the finite concrete call
   graph. Direct self transfers, including `musttail`, are edges of that
   graph. At a measured edge, compare the callee's measure instantiated
   with the actuals after their evaluation against the caller's measure
   at activation entry. Both sides use one ordered schema for the
   component. Components with integer tuples fix the arity and comparison
   order. A structural schema compares a proper owned subvalue against
   the entry value by the rule below. A component can use a different
   schema from a component it calls. When an endpoint supplies no measure,
   the edge is unmeasured and is a marking cause for its caller. When
   both supply measures, a mismatched schema or unproved decrease rejects
   at the edge.
3. **May-not-return marker.** A body must carry the marker exactly when a
   loop or edge gives it a marking cause, it calls through a marked
   formal, or it calls a marked function, with direct and spawned calls
   treated alike. Spawned results can delay the starter at an implicit
   join. Each body mark has a finite chain of such calls to an
   unmeasured site or a call through a marked formal. A cycle of body
   marks with no such root fails. A formal declaration permits actuals
   with at most its stated behavior. A marked actual requires a marked
   formal, and an unmarked actual fits either. Ordinary interface
   correspondence includes the marker. Prelude and host definitions use
   their ordinary declared boundary, with finite ordinary work under the
   trusted base and waiting outcomes under the premises below.
4. **Atomic regions.** Each optional guard evaluation and each block run
   is a finite region. Within each, every ordinary loop has a valid
   measure and every callable boundary used by a call is unmarked.
   Counted loops and their bodies follow rule 1. The existing prohibition
   on waiting calls and nested atomic statements remains part of the
   admission. The containing function's marker supplies no permission
   inside these regions.

### Two readings of an integer measure

Draft STATE-5 provides the loop header versions and next-header inputs.
REL-3's loop invariant row substitutes each input's values into the same
relation. It supplies no relation comparing that input with the prior
header. MSR-3 supplies entry parameter reads. Its explicit `entry(...)`
former is confined to postconditions over written reference parameters.
The candidate needs two precise binding sites for one obligation. The
checker would retain the read of the measure at the header or activation
entry and compare it to the edge read, with no runtime copy. Each side
proves its read domains in its own state by REL-3 and REL-4. No new
arithmetic derivation is needed for the two examples below.

- **Scan in A2.** Write `L` for the length from the unchanged read-only
  reference and `h` for the header's `at`. The continuing path has
  `h < L`, so the subscript is defined and `h + 1` is within the unsigned
  64-bit range. Its next `at` is exactly `h + 1`, after the increment and
  before the labeled transfer. The header invariant `h ≤ L` is a
  fact of the header, and the edge proves `at <= text^.len` again for
  its new value. With the same `L` in both reads, DER-1 refutes the
  negation of `L - (h + 1) < L - h` by the equality for the increment. The
  two exits owe no decrease. A bound on the next `at` by itself cannot
  prove descent.
- **Halving in A3.** The entry `n` is a by-value parameter. The recursive
  edge follows `n > 1`. The positive literal divisor discharges the
  unsigned division domain. The draft operation row for `/` with
  unsigned input and constant divisor publishes `2r ≤ n`, where
  `r` is the value bound to `rest`. Read `r` from the evaluated actual
  and `n` from entry. Under the negation `r ≥ n`, the inequalities
  yield `2n ≤ n`, which contradicts `n ≥ 2`. DER-1 can use the
  published linear bound directly. Comparing a decremented replacement
  against its immediate predecessor would miss an activation that resets
  the counter before making every call.

Each formed expression has finitely many reads of fixed-width integers and
a fixed expression tree. A product of their operand domains is finite and
the image under the expression is finite, even when a mathematical
arithmetic result exceeds the operands' widths. A component comparing
different expressions takes the union of their images per coordinate.
Subtract a lower bound of the common image and read the offset as a
natural number. This preserves order and equality, so it also preserves
lexicographic comparisons. The finite image argument supplies the lower
bound without a separate source obligation. Lean's `Expr.fixedWidthFinite`,
`commonCoordinate_lt`, `ImageTuple.Lex.componentRanked` and `componentOrder_wf`
check these steps. The component order is the lexicographic product of
acyclic component order and the fixed-length tuple order.
`ImageTuple` uses one image list per coordinate for every entry in the
component. An expression supplies a value together with membership in
that list. The call example with measures `-1` and `-2` puts both in
one list and carries the strict comparison into `Checked.call` and A.
Using each expression's own lower bound would give both ranks zero.

### Which owned value is delivered

The entry snapshot for a structural measure is the finite tree of values
owned by the parameter or its selected referent at entry. Follow fields,
occupied enum payloads, Box contents and occupied element positions.
References are selectors and do not add owning edges. The state reached
through a shared handle is also outside the handle's owning tree. Index
handles into pools can describe cyclic logical graphs without making
ownership cyclic. The ordinary ownership rules maintain this boundary
through moves and exclude exchanges between a proper ancestor and its
descendant. In the small model, a tree is inductive, and Lean proves that
a nonempty selection and a preserved transfer give a smaller tree.

For each feasible incoming history at a call, the actual must deliver
the same retained value as the selection of a nonempty owning path of the
entry tree. Verify both origin and preservation. A candidate origin
records the selected entry part when the operation selects or moves it.
Replacement, reconstruction and loss of the proof of identity end that
origin. An effect overlapping the selected value also ends its unchanged
entry-content proof, unless ordinary state facts prove the relevant
selection and contents are kept. Keep every alternative at a join and
require the condition on each. This is evidence about the state and
value, checked at the transfer. It requires no runtime ancestry tags.

| Form | Candidate evidence | Runnable example |
| --- | --- | --- |
| Interior reference | A valid path rooted at the measured referent, followed by a nonempty owning projection to the entry part. Preserve the captured selection and its contents through rebinding, writes and calls. A change to a disjoint sibling can preserve both. | [Borrowed tree count](../../../tests/programs/recursive_tree.wf) |
| Destructuring and move | The operation takes the old part of the owner, gives it to its new binding and invalidates any reference into the consumed owner as usual. The origin denotes the moved value and does not retarget those references. | [Owned list drain](../../../tests/programs/tail_list.wf) |
| Window removal | Removal transfers the actual old element. Prove that the removed position names an entry element and preserve its origin through later moves or destructuring. A current index can name a different value after a shift, insertion or exchange. For successive `take_back` on an entry window, each removal leaves the remaining prefix with its former entries. | [Owned window descent](examples/window.wf) |

The active kernel describes `take_back` as moving the last filled slot
and reducing the length, and its location walk records the removed value
from the version before the operation. The model gives entry values a
root path and extends it when projecting an interior reference or moving
a field. A reference records the path and its entry origin at formation.
At the recursive transfer it reads the current tree of the same owner
through that path, under the ordinary REF-2 validity premise. An in-place
content write at the selected path can preserve reference validity and
change the value supplied by the read. The model borrows `[0]` from the
entry tree once. A write to `[1]` preserves the descent proof. A write
to `[0]` produces a valid read of the replacement and fails the descent
proof because the replacement differs from the entry value.
Window slots are projected from the entry window, and
`takeBack_keepsOrigins` transports their paths across successive removals
to the values checked as recursive actuals. A reference to the root
fails the proper-path check. Losing origin on a moved value and building
a fresh value with the same shape both supply an absent path to that check.
A frame which first recurses and
then updates the returned child can satisfy the descent obligation before
the update. A later call must separately establish the entry origin and
preservation of its own actual.

### Callbacks and the composition boundary

Module checks keep the declared callee or formal, the actual mapping and
the result of checking the decrease against the declared boundaries. A
formal whose measure must be used at a recursive transfer supplies a
measure interface. A measured formal requires the actual to declare the
same measure schema and to prove equality of the corresponding
activation-entry coordinates after parameter substitution, for every
entry meeting the formal's requirements. For a structural measure the
coordinate denotes the same selected entry value and ownership root.
The binding check uses the two signatures and the formal's requirements.
A formal with no measure supplies no descent evidence, even if its
actual has a measure. An absent declaration or a comparison the local module cannot
establish remains an explicit outcome of its edge check. This evidence
can be produced without reading another implementation. Keep the
conservative generic reach of draft CALL-6 for its local summary analysis.
At composition use the resolved edges, including those from nested
function actuals and interface-group members, to decide which concrete
transfers owe a decrease. Composition accepts a cyclic unmeasured edge
only with the caller mark required by rule 3. A cyclic edge with a
written measure and a failed comparison rejects. The mark check walks
the finite graph of calls to marked boundaries and requires a grounded
reason for every body mark. A local module's judgment uses declared
interfaces, as under draft MOD-8.

In [the callback bundle](examples/callback/modules.wfg), the library's
`apply` calls a formal with the same argument. The client's first
version returns immediately. The [second body](examples/callback/client-recursive.wf.in)
preserves the callback's signature and the instantiation at the entry,
but calls `apply` with a smaller actual. The library checks the same
symbolic edge and produces the same evidence in both versions. The
acyclic instance owes no decrease at that edge. The recursive instance
owes a decrease on both transfers and fails at the unchanged transfer
from `apply`. A separate pair in the same bundle decreases on both
transfers. Lean's composition examples use one equal library record and
vary the client edge. They compute local evidence over a small finite
parameter domain from the two declared measures and the feasible actual
mapping. The model's measure fragment is `n + k`, so equality on the
entry parameter is equality of `k`. For `apply(2)` forwarding `1` to a
formal with measure `n`, the local comparison is `1 < 2`. If the actual
were `g` with measure `n + 3`, then `g(1)` calling `apply(2)` would also
prove its local comparison `2 < 4`. The edge returns to the same entry of
`apply` and can repeat. Binding rejects the difference between the
formal's `1` and the actual's `4` before either comparison can be used in
composition. The native builds of both versions exercise the
current Whitefoot compiler, including the finite execution of a cycle
that the candidate refuses because one edge forwards unchanged.

## Arguments and scope

**A.** Assume that every wait this call and its transitive work needs
resolves to its continuation, each required computation is scheduled,
primitives do finite ordinary work, resources remain available and no
context ends the process. The entry and all its synchronous and
spawned callees are unmarked. Their ordinary loops decrease, and every
recursive transfer decreases in its component. All outgoing calls to
different components decrease in the acyclic component order.
By well-founded induction on those orders,
each required callee at that entry finishes. In one activation, follow
its finite control structure. For a measured loop, induct on the
header rank for the continuation of that loop, and use the same
finite-region argument for its body, inner loops and calls. Counted
loops give a finite induction on trips. This proves finite completion
from the entry through return, propagated exits and finite cleanup.
Even a self-tail transfer is a logical recursive edge. Each completed
wait contributes finite work and a return to the continuation, so the
finite execution uses only finitely many of them. A host outcome that
never arrives or a join whose child never completes violates the wait
premise. Process termination and exhaustion are the separate external
ends described by WAIT-2 and SCOPE-3.

For a `spawn`, the proof uses the started call as a child in the
activation induction tree, with the rank of its evaluated and transferred
actuals. The child has the same descent and mark obligations as a direct
call. The parent's segment from start to join uses its own checked local
continuation. At the join, the child induction and resolved-wait premise
supply completion and, for a binding spawn, the result. The abstract
`.await .join` step records this handoff. The finite child and parent
segments can be interleaved, with host and shared observations taken
from that execution. The model does not move a child ahead of parent
effects or import the child's body as caller evidence. Duplicate this
argument for the finitely many starts in the parent's finite segments.
For example, in the zero-argument run of `service.wf`, the started call
owns the queue handle, acquires its one item, returns `unit`, and makes
the starter's implicit join at return ready. A one-shot pump body with
the same `atomic` and direct return also has an unmarked candidate
signature. The runnable service additionally exercises the variant
whose ordinary loop needs a mark.

For a labeled `continue`, the resolved label determines the loop whose
entry versions are used. Each abandoned inner region first executes its
finite derived releases and loses its scope-local references. Any
exited atomic block releases access to its target as its block ends.
The path delivers the retained bindings to the target's continuation,
with the counted update only when that target is a counted loop. For an
ordinary target compare the state delivered after cleanup with that
target's iteration header. For example, A2's `continue @scan` ends the
lexical lifetime of `byte` and delivers the incremented `at` to `scan`.
If it leaves an inner counted loop on the way there, that inner loop's
binder is discarded. In the model this continuing path is the checked
body segment of `Checked.loop`, with its cleanup included as finite
updates. An edge that leaves a loop is represented by the continuation
of the enclosing region rather than a continuing edge for that loop.

**B.** Apply the same finite-region argument to each guard evaluation
and each block. Their calls are unmarked and cannot wait. A false guard
ends that evaluation and can leave the statement waiting. It can be
evaluated again after a relevant change, and there need be no bound on
the number of evaluations over the whole lifetime of the statement.
A selected block reaches its exit, which releases the held objects.
The statement's progress before selection still depends on its guard
and the applicable WAIT-2 premises. For R5 the first context keeps
stepping in the loop and never releases the object. A competing
unguarded statement cannot take effect while that hold persists.

**C.** Take a program without any marked function, under A's premises
on ordinary work and available resources. For this argument, stop each
strand at its next legal wait or completion. The induction for A and B
applies to the preceding ordinary work and needs no host outcome for
that prefix. Under [draft WAIT-2](https://github.com/Ming-Research/Whitefoot/blob/0c096d2ce5a4e641fce9f4945de7febbdffda0d4/spec/next/kernel-spec.md#L81-L86),
beginning an atomic statement, a waiting host call or a join counts
even if the operation completes immediately. Apply the argument to
each permitted overlap member as its own strand, with its caller's
join as a wait. After resumption, the same argument applies from the
next point. This gives more than WAIT-2's first premise of progress, which
lets as many contexts as drivers compute without a wait. A block
contains no wait, so the argument also takes a strand out of each block it
enters, which is WAIT-2's second premise. Its
scheduling guarantee then gives the next step to a ready strand, one
with a produced host outcome, or one whose join target has completed.
It also gives eventual effect to a begun unguarded statement or one
whose guard stays true. A schedule that stutters forever while a
strand is ready shows why the scheduling guarantee is needed. The main
Lean model separates `ReachesWaits`, the premise `BoundedComputing` that
it implies at every driver count, `Fair` and `StarvationFree` in
[Interpreter.lean](../../../proof/Whitefoot/Interpreter.lean).
The local termination argument does not establish unconditional fairness
or prove that a runtime discharges it. A group which waits forever for
false guards can still satisfy that premise.

**D.** Consider an infinite sequence of a strand's own steps with no
legal wait. Assume it takes only finitely many unmeasured loop backedges
or unmeasured recursive edges, then start after the last. A finite
nesting of active source frames is present at that point. At each new
call, component order decreases, or a measured edge within a component
decreases in the entry rank. An infinite chain of such calls is
impossible. With finitely branching activation bodies, infinite total
work then requires some activation with infinite local work, hence an
infinite ordinary loop or infinite work in an entered body. Descend
through the finite nesting of loops in that activation. The innermost
infinite repetition has infinitely many continuing edges, which either
are unmeasured or contradict well-founded decrease. The same argument
applies to a loop that repeatedly calls a terminating helper. Thus some
unmeasured site of a marked function is taken infinitely often, even if
several sites participate. A marked `spin` gives a one-site example.
Marked code still can spin continuously. This step imposes no
requirement to wait on an unmeasured backedge.

The [standalone model](Model.lean) defines small steps independently of
rank checking. A finite path to a halted command excludes an infinite
path with the same outcomes by step determinism. `finiteRegion` proves
that path from `Checked`, and `A` and `B` specialize it to an unmarked
call and a wait-free region. `B` needs only the checked book of
nonwaiting functions. The outcome function supplies each host outcome,
join result or state acquired for one guard attempt. A false attempt
ends that guard region and returns to acquisition. In A the number of
such retries before the granted successful attempt is a natural number
from the resolved external history. `Checked.atomic` requires each
false attempt to consume part of that number. It is an execution
premise, with no rank for retries written or proved by source authors.
For any finite resolved history, recording its suffix length in the
abstract state gives the required decrease, regardless of how many
false evaluations precede the true one. In B each guard is finite on
its own, including the guards of statements whose wait never resolves.
The model follows a false attempt from state zero to another
acquisition in state one, and A proves that the invocation then reaches
the block and returns after the second acquisition sees state two.
The model does not run a scheduler or represent host release failures,
source parsing, lock implementation, or machine allocation. Structured
regions stand for already checked normal and abrupt continuations.
Ownership is modeled as a finite tree with a checked relation to its
selected parts. Its correspondence to every Whitefoot storage operation,
the modular evidence interface, and C and D are paper arguments.

The [Lean CI run](https://github.com/Ming-Research/Whitefoot/actions/runs/49789383086)
on `f19402740f62db26e7b35d94c056b73275086181` checked the model with
`perl ../.github/run-check.pl proof-build lean TerminationProbe.lean` from
`proof/`, using Lean 4.35.0 and a byte-identical copy of the research model.
Lean reported only `propext` and `Quot.sound` for the five printed results.
The recursive call and wait-free loop both use the rank of `256 + n`
for an unsigned 8-bit operand `n`. Their decrease goes through
`ImageTuple.Lex.componentRanked` before A or B applies `componentOrder_wf`.
Replacing the decrement with the unchanged operand makes Lean fail at
the strict decrease obligation. Five other modified copies failed after
allowing marked calls in atomic regions, ignoring a failing cyclic
decrease, accepting an ungrounded mark, letting a mark excuse a failed
written measure, or accepting the shifted callback measure. The positive
controls cover a resolved host wait and join, a false guard followed by
success, and two entries of the same inner loop with fresh ranks.
The recursive reset example starts at 31, sets its counter to 32, then
self-calls with 31. Its small-step trace returns to the same activation
entry, and inversion of `Checked.call` yields the impossible entry
comparison `31 < 31`. The same edge checks for an activation that enters
at 32. Changing only that control's entry to 31 made Lean exit 1 at the
strict comparison.
In the [earlier reference probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49787697656),
the same regression failed because the model kept reading the old child
after the in-place content write. A [subsequent run](https://github.com/Ming-Research/Whitefoot/actions/runs/49787952060)
passed both write cases with the reference formed before either write.

## Runnable examples

Each row lists a current Whitefoot entry with success or an observation
boundary, and the verdict after attaching the candidate annotations
described in the row. Shared test executables contain several examples.
Each candidate verdict concerns the named construct with its surrounding
obligations discharged. The native invocation argument count only selects
which example executes.

| Case | Current entry and observation | Candidate judgment |
| --- | --- | --- |
| A1 | [Finite](examples/finite.wf), sum of eight indices is 28 | Accept counted iteration with no measure. |
| A2 | [Finite](examples/finite.wf), scan finds two spaces | Accept scan with `decreases text^.len - at`. |
| A3 | [Finite](examples/finite.wf), halving eight takes three steps | Accept `halve` with `decreases n`. |
| A4 | [Tree count](../../../tests/programs/recursive_tree.wf), [list drain](../../../tests/programs/tail_list.wf), [window](examples/window.wf) return status zero | Accept the entry-tree measures. The window loop uses remaining length. |
| A5 | [Service](examples/service.wf), one item in the queue and no argument returns zero. An extra argument leaves the service waiting for another item and the starter joining. | Accept the unmeasured pump and its starter with both signature marks. |
| A6 | [Finite](examples/finite.wf), block counts three iterations and calls the scan, then reads back five | Accept the counted block and call through the unmarked, proved scan. |
| R1 | [Unmeasured](examples/unmeasured.wf), one argument enters `spin_forever` | Reject its unmeasured loop with the function unmarked. |
| R2 | [Unmeasured](examples/unmeasured.wf), two arguments enter `wait_zero` with one | Reject `decreases remaining` at the unchanged continuing edge. |
| R3 | [Unmeasured](examples/unmeasured.wf), three arguments enter `self_forever` | Reject the unmarked unmeasured self transfer. |
| R4 spawn | [Service](examples/service.wf), use the same entry as A5 | With the pump marked and starter unmarked, reject the starter at its propagation obligation. |
| R4 binding | [Unmeasured](examples/unmeasured.wf), four arguments exercise the instantiated formal | With `spin_forever` marked and the function formal unmarked, reject its binding. |
| R5 | [Atomic loop](examples/atomic-loop.wf), zero arguments returns zero, one enters the unmeasured loop | Reject the loop inside the atomic block even when the enclosing function is marked. |
| R6 | [Fresh child](examples/fresh-child.wf), zero arguments returns zero after eight transfers, one grows until the cap | Reject the structural measure at the recursive transfer into the new child. |
| R7 | [Unmeasured](examples/unmeasured.wf), zero arguments calls `ordinary_return` and returns zero | Reject a marker on `ordinary_return` with no marking cause. |
| Marked spin | [Unmeasured](examples/unmeasured.wf), one argument reaches the same loop as R1 | Accept the loop with `spin_forever` marked and its call chain marked. |
| Acyclic callback | [Callback graph](examples/callback/modules.wfg), `apply` forwards to a client that returns | Accept under rule 2 because the edge is outside a cycle. |
| Callback cycle with forwarding | [Recursive client](examples/callback/client-recursive.wf.in), `apply` forwards unchanged and the client decrements before it calls `apply` again. The entry returns zero. | Reject under rule 2 at the measured transfer from `apply` to the client. |
| Callback cycle with decrease | Both graph versions run `apply_smaller` and `visit_smaller`. The entry returns zero. | Accept under rule 2 because both transfers decrease. |

The controls and finite cases ran in [native CI](https://github.com/Ming-Research/Whitefoot/actions/runs/49781237114)
on `dce44ef15b85e7a5a2c818831603bdc5c5d7eb07` through
`termination_research_finite_programs`, `termination_research_marked_controls`
and `termination_research_concrete_callback_cycles` in the compiler's
program suite, together with the probes for R5 and R6. The callback test
also required the two `--check-module pkg::library` outputs and statuses
to agree. Each of the four nonreturning argument modes in
`unmeasured.wf` hit the test's 200 ms deadline. The service's waiting
mode reported an unresolved guard and an implicit join. The corresponding
native observations for R5 and R6 are above. These processes were
separately bounded and the expected outcomes of the finite controls were
checked independently.

A reproduction can select those named tests on that revision in the fast
workflow. Under a hosted probe with the current compiler available,
compile a single-file entry by passing its source path and `-o OUTPUT`.
For the callback pair use `--graph PATH/modules.wfg --entry callback -o OUTPUT`.
In a scratch copy of that graph, replace only `client.wf` with
`client-recursive.wf.in` and repeat. In each copy, run the library-only
compiler check with `--graph PATH/modules.wfg --check-module pkg::library`.
Set `WF_DRIVERS=1` for the R5 and R6 runs. For R5 run the `spin` mode
under a 200 ms process deadline. For R6 run both the zero-argument
control and the `grow` mode through `prlimit --as=1342177280 --core=0 --`,
with a two-second deadline on `grow`. Require the finite controls to
return zero and the capped `grow` invocation to exit unsuccessfully
with the exact standard-error record `{"resource":"heap"}` followed
by a newline. For the standalone model run the Lean version pinned in
`proof/lean-toolchain` on `Model.lean` in hosted CI. It imports only
Lean's standard library.
