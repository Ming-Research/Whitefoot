# How the first concurrent case can be proved

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [First case](FIRST-CASE.md) · [Schedules](SCHEDULES.md) · [Prediction](PREDICTION.md)

This record belongs to item #1175. It holds what the item's research measured
and read on main `d67043cfc` before any proof was written: how many
executions [bound_context_block_end.wf](../../../tests/programs/bound_context_block_end.wf)
has, what the kernel pays to follow them, and where the shared definitions of
[FIRST-CASE.md](FIRST-CASE.md) do not yet fit two strands. The probe files
are in [first-case-walk](first-case-walk/); each was copied to
`proof/Fixtures/` on the item's branch and run by the `proof` check, which
shows a failing `#eval`'s text.

## Measurement 1: how many executions, and what a step costs the kernel

This run was exploratory: it had no criterion written before it. Its probes
are [Counts.lean](first-case-walk/Counts.lean) and
[KernelLadder.lean](first-case-walk/KernelLadder.lean), run on commit
`aa47230d5` of the item's branch (fast workflow run 49478620127, the whole
`proof` job 85 s).

`Counts.lean` follows every interleaving of `firstCaseCode` from
`Machine.start` under the empty environment with native code. A node is a
machine reached by one schedule prefix, so two prefixes that reach the same
state are two nodes.

| Program | Nodes | Ends | Ends with a status | Depth | States | Stuck nodes | Races | Steps reading the environment |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| the first case | 2595 | 189 | 189, all status 0 with the events of `firstCaseOrder` in order | 28 | 48 | 0 | 0 | 0 |
| `2_u64 / value^` in the child's block, guard kept | 2595 | 189 | 189, all status 0 | 28 | 48 | 0 | 0 | 0 |
| the same without the guard | 2599 | 192 | 189 | 28 | 50 | 4 | 0 | 0 |

- "States" counts the distinct pairs of steps the two strands have taken.
- "Races" counts the ends whose trace `races` finds a race in.
- "Steps reading the environment" counts the strands whose next row ends in an
  overlap site, a host call or an input, or that wait for a host outcome.
- The three ends of the unguarded variant that have no status stop with the
  child stuck: "the domain of /'s row does not hold at its operands".
- The nodes above depth 8, 12, 16, 20, 24 and 28 number 11, 38, 246, 894,
  1650 and 2406.

`KernelLadder.lean` has the kernel evaluate executions by `decide +kernel`
and reads the clock between theorems.

| What the kernel evaluated | Time |
| --- | --- |
| 10 steps as `pick` takes them | 0.40 s |
| the whole picked execution | 0.60 s |
| the picked execution again, then `races` of its trace | 4.5 s |
| every interleaving to depth 8 (11 nodes) | 0.39 s |
| to depth 12 (38 nodes) | 0.53 s |
| to depth 16 (246 nodes) | 1.21 s |

From depth 12 to depth 16 the kernel paid 3.3 ms for each further node.
`races` of one trace costs about 3.9 s, so evaluating it at all 189 ends
would take over 12 minutes.

The same run checked two more things.

- **The stores of two strands' arrivals.** At the child's arrival at its
  block, the store `arrivalsOf` gives differs from the child's entry store at
  the root context's binding `value@[1, 0, 2, 0]`. The root context's 15
  arrivals hold 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0 bindings of the
  child's activation.
- **A second program.** [share-pos-guard-progress-through-relay.wf](../../../tests/conformance/cases/share-pos-guard-progress-through-relay.wf)
  runs from its source on the machine with `firstCaseParams` and its own
  releases, and ends with status 7 after 27 steps of the root context and 17
  of the started one, as its manifest entry says.

## Measurement 2: the whole walk with a proof's checks

**Question.** Can the kernel follow every interleaving of the first case with
the checks that its safety and progress need, at a cost `proof.yml` can
carry on every run?

**Comparison.** [KernelWalk.lean](first-case-walk/KernelWalk.lean) has three
theorems, each by `decide +kernel`, and reads the clock between them:

1. the plain walk of all 2595 nodes;
2. the walk that checks at every node that no strand is stuck and no step
   reads the environment, and at every end that the status is 0 and the
   events are in order;
3. the walk that checks at every end that the trace has no race, by a check
   that computes happens-before only from an event that a later event
   conflicts with.

Native guards check first that all three hold, and that the cheaper race
check and `races` agree at every end.

**Criterion, written before the run.** The method is rejected if the three
walks together take more than 120 s of the kernel's time on the CI machine,
or if any of them does not reduce. The proof would then need the 48 states
closed under steps with the trace erased, which needs a lemma that a step
does not read the trace and a way to tell two machines apart without
comparing the functions they hold. Under 120 s the method is taken, and the
walks are split over modules that build at once.

**Result.** The method is taken: the three walks took 72.7 s together and
each reduced. The run is of commit `43deeae00` (fast workflow run
49480163430; the whole `proof` job took 147 s, against 85 s in measurement
1). The longest trace at an end has 56 events.

| Walk | Kernel time |
| --- | --- |
| plain, 2595 nodes | 9.0 s |
| with the stuck, environment, status and order checks | 20.5 s |
| with the race check at each of the 189 ends | 43.2 s |

The native guards held: all three walks are true, and `races` finds no race
at any end either. The cheaper race check was therefore compared with
`races` only on traces without a race; that it agrees on a trace with one is
for its proof to show. The second and third walks repeat the first's steps,
so one walk with every check would cost less than their sum; the race check
is the largest part, about 180 ms for each end.

## Measurement 3: the order of the arrivals, and the environment as a variable

Two questions, each with its criterion written before the run. The files are
[ArrivalOrderProbe.lean](first-case-walk/ArrivalOrderProbe.lean), which was
in `proof/Fixtures/` for its runs, and
[EnvVariableProbe.lean](first-case-walk/EnvVariableProbe.lean).

**The order of the arrivals.** `Describes` then read the arrivals of an
execution from the list `Execution` accepts (item 1211 later removed that
argument), whose newest machine comes first, and
`FirstCaseFactsWith` gives it `arrivalsOf`, whose `arrivalSteps` takes the
head of its list as the start. The fixture of the first case gives
`arrivalsOf` a list from the start, so it does not pass through this
connection. Does the list `Describes` gave `arrivalsOf` yield the arrivals of
the execution?

*Comparison.* One execution of the first case, built newest first by a
schedule that steps the first strand that can step, with a proof that the
list satisfies `Execution`; and the same machines from the start. Of each
list the file reports the number of arrivals, the first three points, the
edges the loop header's arrivals took, how many of the root context's
arrivals have the start's store as their entry, and how many of the started
context's have the store of the machine in which that context first exists.

*Criterion.* The fault holds if the newest-first list differs from the
other in the first points, in the header's edges or in the entries. It is
withdrawn if the two agree in all of them. The list from the start must give
what the fixture's guards give of the picked execution: the entry of `main`
first, the edges `[some 0, some 1]`, and every entry right.

**The environment as a variable.** `SafeRuns` and `FirstCaseProgress` speak
of `env.unordered` for every `env`. Can the kernel follow the walk with `env`
a variable, so that a walk it accepts is one no step of which read the
environment, and no theorem about such steps is needed?

*Comparison.* The walk of measurement 2 with the stuck, status and order
checks, under `env.unordered` for a variable `env`, closed by `Eq.refl true`
that the kernel alone checks; and as a control a Boolean that reads a host
outcome of `env.unordered`, closed the same way, which the kernel must
refuse.

*Criterion.* The route is taken if the kernel refuses the control and
accepts the walk within 60 s, three times measurement 2's 20.5 s for the
same walk with one check more. Otherwise the part proves the theorem that a
step whose row is no host call, input or overlap site is the same under
every environment.

**The runs so far.** The first run (commit `264190a90`, both files, fast
workflow run 49486601528) ended with its proof job cancelled and no message
of either file. The engine recorded no duration for the job. `fast.yml`
gives the job 20 minutes, and the distance between this job's number and the
next job's of the run is about 25 times that of a run whose job took a
minute, so the job probably met that limit: an inference, not a reading. The
second run (commit `b09f9b1f4`, the arrivals' file alone, run 49491059251)
was stopped 58 s into the build by the runner's own shutdown (exit code 143,
"The runner has received a shutdown signal"), before the file was built, and
says nothing of either question. The third run (commit `e48e0c255`, the
same files, run 49491378236) was stopped the same way 76 s in, at the same
stage of the build. Two runs then tell the file from the runner: one with
the file's one theorem about closed machines replaced by a theorem of any
code and schedule, and one with no file of this measurement at all, which
must pass as main does. The run with no file passed in 77 s (commit
`4de08e6aa`, run 49492278960), and the run with the theorem restated built
the file (commit `73d3476c8`, run 49492274377): so what stopped the runner
was the theorem `newestFirst_execution`, whose statement held the closed
list of machines and whose proof was a term the elaborator had to compare
with it. Why that comparison exhausts the runner is a guess: it reduces the
machine's steps outside the kernel. The first run held the same theorem, so
it says nothing of the environment as a variable either, and that question
is withdrawn unmeasured: the part that owns the walk (#1194) proves the
theorem about steps that do not read the environment.

Of the arrivals, that run returned two of its four reports, the other two
lost to an error of this file's own (a function's argument without its
type):

- the list has 29 machines, the newest ended and the oldest not, as
  `Execution` takes it;
- the points `arrivalsOf` reads of it are neither the points it reads of the
  same machines from the start nor those in reverse; from the start they are
  the fixture's points, for both contexts.

The run was repeated with the error mended.

**Result** (commit `469290ce3`, fast workflow run 49492732689). The list is
`runSched` from the start, which the file's theorem `runSched_start` proves
an `Execution` for any code and schedule.

| What `arrivalsOf` reads | of the list newest first, as `Describes` gave it | of the same machines from the start |
| --- | --- | --- |
| Arrivals | 20 | 21 |
| First three points | `main[2]` phase 4, `main[2]`, `main[1]` phase 2 | `main[0]`, `main[1]`, `main[1]` phase 2 |
| Edges the loop header's two arrivals took | none, none | 0, then 1 |
| Root context's arrivals whose entry is the start's store | 0 of 15 | 15 of 15 |
| Started context's arrivals whose entry is the store where it first exists | 0 of 5 | 6 of 6 |

The fault holds by the criterion. Read as `Describes` called it,
`arrivalsOf` loses one arrival of the started context, begins at the end of
`main`, gives no arrival its activation's entry and gives the header no
edge. From the start it gives the fixture's points, the edges and every
entry. So `FirstCaseFactsWith`, and every statement of part L8 that reads
`Describes` with `arrivalsOf`, speaks of a mirrored execution until
`arrivalSteps` reads the list as `Execution` gives it; the fixture's guards
did not see it because they pass the list from the start.

## Parts that can start on main's definitions

Two parts need no definition that main lacks, and neither reads the other.

### Acceptance from the source

- **Proves** `FirstCaseParses` and `FirstCaseAccepted` as
  [FirstCase.lean](../../../proof/Whitefoot/FirstCase.lean) states them, and
  by the kernel the facts that are still runs in
  [FIRST-CASE.md](FIRST-CASE.md): GIVE-1 finds no failure; the only join of
  the code is the point after the root context's atomic statement; that
  point joins `pending` and goes on to the scope exit and the loop's update.
- **Uses, unchanged:** `judgeRecord`, the literals `firstCaseBytes`,
  `firstCaseItems` and `firstCaseTree`, `giveFailures`, `sourceRejections`
  with `firstCase_views_pass`, and the two general theorems
  `recognitionExact` and `grammarUnambiguous`, both proved.
- **Route.** `workedExampleCanonical_of` in
  [Worked.lean](../../../proof/Whitefoot/SyntaxProof/Worked.lean) proves the
  same claim of the specification's worked example: the kernel checks raw
  formation of each candidate segment, each token and each item's shape on
  literals; `rhsRests_sound` and the completeness half of `RecognitionExact`
  make the recognizer derive the items; `GrammarUnambiguous` makes its tree
  the literal; `judgeRecord_pass` joins them. The lemmas that name the
  worked example's literal are about 200 lines. The first case is smaller:
  701 bytes against 1148, two items against six, and one word at column
  zero, `fn`, so one case split where the example has three. The part states
  that chain once over a literal and its kernel-checked facts and uses it for
  both programs, so nothing is copied.
- **Wrong results that must fail.** `refusedCase_views_reject` already
  refuses the WAIT-3 case. A fixture guard checks that a tree with one
  production changed is not what the judgment derives.

### The two schedules, as two executions

- **The fault.** `FirstCaseReachable` asks for a machine where the child is
  at its statement with the state 0, and one where it is at its statement
  with the state 1 before its effect. One execution, in which the child
  begins first and the root then writes, has both machines, and the fixture
  finds both in the one list `firstMachines`.
- **Restated.** The machine records the step at which a statement begins
  (`EvKind.atomicBegin`), so the proposition can speak of that step:
  1. a reachable machine whose trace holds the child's begin and no effect
     of the root's statement, the child at its statement, the state 0 and
     the root not completed;
  2. a reachable machine whose trace holds the root's effect and no begin of
     the child, the state 1, and whose next step of the child begins its
     statement with the state still 1;
  3. no execution passes through a machine of each kind: of two machines of
     which the second is reached from the first, one is not of the first
     kind while the other is of the second.
- **Uses, unchanged:** `Reaches`, `stepBy`, `Machine.start`, `AtAtomic`,
  `StateHolds` and the events. The proposition itself changes, in
  `FirstCase.lean`.
- **New general lemmas,** for any code: a list of strands whose steps are
  all defined reaches the machine it ends in; and a step only adds events to
  the trace, so the trace of a machine is a prefix of the trace of every
  machine reached from it. Part L1's `stepsAppendToTheTrace` proves the
  second for one step. Clause 3 follows from it alone.
- **Proof of 1 and 2.** Two schedules written out, each followed by the
  kernel. The kernel followed a whole execution in 0.6 s in measurement 1.
- **Wrong results that must fail.** Each schedule fails the other clause's
  check, as a fixture guard; the two guards that find both machines in
  `firstMachines` go.
- **The record.** The rows of [FIRST-CASE.md](FIRST-CASE.md) that class both
  schedules as a run "in that execution" are corrected with it.

## Second batch: safety, progress and the frame lemma

Measurement 2 chose the kernel's walk, so safety and progress share one
interface, the walk and what a true walk proves. Four parts follow. None
reads the acceptance part, the order of `arrivalsOf` or the proposition of
the facts. What each statement below rests on is a reading of the source
unless a measurement is named; none is proved yet.

The four parts are the items #1194 (the walk), #1195 (safety), #1196
(progress) and #1197 (the frame lemma). The first batch was #1192
(acceptance) and #1193 (the two schedules, merged as PR814, with
`StepsAppendToTheTrace` proved for any code). #1195 and #1196 merged their
general lemmas (PR816: the race check by events and the race of a prefix;
PR815: where a fair execution ends), and the steps that use the walk on the
first case are the items #1201 (safety) and #1200 (progress). A third batch
is one item, #1204: the variant with `2_u64 / value^` in the started
context's block, on the machine, where the guarded one never sticks and the
unguarded one reaches a division by 0 (measurement 1). What the judgment
says of that division stays with the facts.

### The walk (any code; main's definitions only)

- **Defines** the walk as a Boolean function of a code, an environment, a
  bound and a machine, with a value carried along each path: it checks a
  test at every machine, follows each step `stepBy` gives a strand of the
  machine, and checks a test of the carried value where no strand steps.
  [KernelWalk.lean](first-case-walk/KernelWalk.lean) holds the form measured,
  without the carried value.
- **Proves,** of a walk that is true from a machine: every machine `Reaches`
  gives from it passes the test of a machine; every chain of steps from it
  that ends where no strand steps passes the test of an end, on the value
  its machines gave; no chain of steps from it is longer than the bound.
  `stepStrand` answers `absent` for an identifier that names no strand, so
  the steps of the strands in the list are all the steps.
- **Every environment.** `SafeRuns` and `FirstCaseProgress` speak of
  `env.unordered` for every `env`, which keeps the host's outcomes, the input
  values and the overlap choice of `env`. The interpreter reads them at four
  places of `Interpreter.lean` (lines 323, 378, 385, 522). The part (#1194)
  proves that a step whose row is no host call, input or overlap site is the
  same under two environments, and gives the test of it a walk includes. The
  other route, the kernel following the walk with the environment a
  variable, was not measured (measurement 3).

### Safety (waits for the walk, and for the two schedules' lemma that a step only adds events)

- **Proves** `FirstCaseSafe` as main states it, and two new propositions:
  no reachable machine at which no strand steps has not ended; and every
  end has status 0 and the events of `firstCaseOrder` in order, the last
  handle's end and the object's end of life before `ended`.
- **Its own general lemmas,** on main's definitions and so open to start at
  once: a race check by events is true of every trace `races` is true of
  (from `hb_iff_transGen`, proved); a race of a trace is a race of every
  trace it is a prefix of. With the lemma that a step only adds events and
  the walk's bound, no race at the 189 ends gives no race at any machine.
- **Cost.** Measurement 2: 20.5 s for the checks of each machine and 43.2 s
  for the race check at the ends, less in one walk.

### Progress under `Fair` (waits for the walk only)

- **Proves** `FirstCaseProgress` as main states it, with `Fair` alone.
- **Its own general theorem,** on main's definitions: where no chain of
  steps from the first machine is longer than a bound, a fair execution has
  a turn after which no strand steps, and its machines up to that turn,
  without the turns that took no step, are a chain of steps. A strand that
  could step at that turn would by `Fair` step later or stop being able to,
  and the machine no longer changes.
- **The first case** then needs one walk whose carried value records that
  the state held 1 at a machine and 2 at a later one, and whose test of an
  end reads the status and `firstCaseOrder`.
- **Wrong results that must fail.** The walk of a code whose root context
  joins before its atomic statement is false: its child never has a true
  guard, and the end is no end with status 0.

### The frame lemma (any code; main's definitions only)

- **States and proves,** for a step `stepBy` gives strand `s`:
  1. every other strand of the machine has the same record after the step.
     The strand list is written in `Interpreter.lean` only by `setStrand` of
     the stepping strand's record and by adding a started strand at its end;
  2. the store differs only at a root the step's own events write or
     consume, at the bindings of an activation the step begins or ends, and
     at the roots of an object the step creates or whose life it ends;
  3. an object's record differs only with an event of its lifecycle in the
     step's events.
- **The first case's sentence** follows by the walk: at every machine where
  the root context's step writes the state and the child waits at its
  statement, the child's frames and handles are the same after it and its
  guard reads a different value. The same lemma is then read on the relay
  program of measurement 1, whose waiting child has two frames and two
  objects.

## Fourth batch: the facts

The owner chose the proposition that speaks of each machine: at every
machine of every execution, the state the rules give the point of each
strand about to execute a row covers the store there, read through that
strand's own bindings and, inside an atomic statement, its object's state.
The facts were split into three parts that read main only and a fourth that
joins them. The three have merged:

- **Arrivals and the proposition, for any code** (#1213, PR832):
  `Ready`, `readyOf`, `readyArrivals` and `CoveredRuns` in
  [ReadyArrivals.lean](../../../proof/Whitefoot/ReadyArrivals.lean), with
  `ArrivalReady`, `ReadySinceArrival` and `ArrivalsCovered` proved. The
  arrivals are read from the start in one pass (`arrivalRecords`), and
  `placesAt` places a reference parameter's referent where its reference
  pointed at the activation's entry, and what an atomic statement's binding
  refers to where the binding points at the arrival.
- **The cover check is sound, for any setting** (#1214, PR826):
  `checkCovers_sound` and `checkCovers_covers` in
  [CoverCheck.lean](../../../proof/Whitefoot/CoverCheck.lean).
- **The rules for the first case's constructs** (#1215, PR833): the
  symbolic code of a `Source` (`srcCode`, `StateSourceCode.lean`), with the
  counted loop, the atomic statement, the starting call, the join and the
  prelude's calls; each edge's `Arrive.owns`; the scope end `Act.leave`, by
  the draft's new STATE-3 line "A root that leaves scope [REF-2] has no
  version in the state from then on"; and the first case's code, setting and
  derivation, `firstCaseSym`, `firstCaseStateSetting` and `firstCaseDerives`
  ([FirstCaseState.lean](../../../proof/Whitefoot/FirstCaseState.lean)).
  `Fixtures/FirstCaseStates.lean` decides STATE-1 natively at every arrival
  of two executions (`walkCovers`) and holds seven wrong codes that each fail
  where they should.

The frame lemma (#1197, PR822) has merged too: `FrameWrites`,
`FrameRecords`, `FirstCaseWaitingChildKept` and `FirstCaseWaitingChildMet`
are proved; on the relay program `RelayWaitingChildMet` is proved, and
#1209 proved `RelayWaitingChildKept` over its 828 distinct machines
([FIRST-CASE.md](FIRST-CASE.md#the-relay-program-distinct-states-item-1209)).

The fourth part is this item's, and nothing it reads is still to merge:

- the witness the fixture's `walkCovers` builds (`Wit`, `witnessOver`)
  moves to the library, so the kernel walk and the fixture read one copy.
  The witness bears on whether the walk passes, not on what a true walk
  proves: `Covers` is `∃ v, CoversUnder`, and `checkCovers_covers` takes any
  valuation whose places and join choices are the arrival's;
- a walk of any source program whose carry keeps the previous machine, the
  arrival records (by `arrivalsInto`, the step `arrivalRecords` takes), each
  activation's witness and the problems found so far, each with its point,
  its strand and whether the strand arrived at that step. The walk's `node`
  sees no carry and its `carry` sees only the new machine (`Walk.lean`), so
  the check is in the carry and the leaf tests that no problem was found.
  On a clean run the list stays empty, so the kernel pays nothing for it; on
  a wrong code it says where the check failed. The fixture's
  per-execution `walkCovers` becomes the same step folded along one
  execution, read at its arrivals. A true walk gives `CoveredRuns` under
  every `env.unordered`: every execution extends to a path that ends where
  no strand has a step (`walk_ends`), whose leaf found no problem
  (`walk_final`);
- the first case's walk by the kernel, then `FirstCaseFacts` and
  `FirstCaseArrivalsCovered`;
- the states compared with #1174's prediction
  ([PREDICTION.md](PREDICTION.md), "Facts at each actual arrival"): at each
  point it names, the state holds the fact or the root's version it
  predicts, and some execution reaches a strand ready there (`anyWithin`,
  `WalkTests.lean`); and no state holds what it says must not hold, the
  object's state after either atomic statement ends or `pending` between
  the start and the join. `FirstCaseFacts` holds of states with no facts as
  well, so this is what shows the states are not empty, from an oracle the
  code did not write;
- the division as judged: the two variants' bytes derive their trees by
  the refused case's route (`FirstCaseProof/Refused.lean`), so the
  judgments are of a source and not of a literal tree; the typing
  stand-ins of `FirstCaseState.lean`, which now read `firstCaseSource` by
  name, become functions of a source and its parameters, so that the two
  variants get their symbolic code by the same rules; then the guarded
  judgment, one more walk, and the unguarded refusal, one path. Both read
  the division's obligation on the machine the same way: the ready
  strand's step is not stopped because the row's Domain fails. The guarded
  half needs a lemma that the step's divisor is what cover gives the
  state's divisor term: the row reads `value^` where the reference in
  `value` points, which is where `placesAt` places that root;
- the composition, `FirstCaseWhole`.

Before the whole walk, the cover checks along one path are timed, as
measurement 4 below.

## Fifth batch: the division's parses and the divisor the row reads

What the fourth part had grown to was split once more (the owner chose it
in `split_rest`): two parts that read main only became items of their own,
and both have merged.

- **The division variants' bytes derive their trees** (#1256):
  `GuardedDivisionParses` and `UnguardedDivisionParses` in
  `FirstCaseDivision.lean`, proved in `FirstCaseProof/Division.lean` by the
  refused case's route. The division's judgments are then of a source.
- **The divisor the row reads** (#1257): `InfixReadsReferent` and
  `StepStuckAtDomain` (`ReferentOperand.lean`): at a ready strand whose
  next row is an infix over two atoms, the second a place `x^`, the row
  applies the operation to `rootHeld` of the referent root, and a step
  stopped by the operation's Domain is stopped at that value; and
  `DivisionStuckOnlyAtZero` (`OpProof/DomainFailure.lean`): `u64`'s `/`
  fails its Domain only where the divisor is 0.

This item joins them: the guarded variant's state at the division gives
the divisor its guard fact through cover, and #1257's theorems carry that
to the machine's step.

## Measurement 4: what the facts walk costs

**Question.** Can the proof check carry a facts walk of the first case and
one of the guarded division variant, which check every ready strand's cover
at every machine (`factsWalk`, `FactsWalk.lean` at `3d4017055`), within the proof stages'
time budgets and memory limit?

**Comparison.** The probe's modules, each run in `proof/Fixtures/` as a
Lean process of its own and kept in `first-case-walk/` once their numbers
were in (`FactsProbeBase.lean` and the modules beside it), follow one
execution of the first case, each step taken by the first strand that has
one, by `decide +kernel`, and read the clock and the Lean process's peak
resident memory (`VmHWM`) before and after:

1. the steps alone (`K1`);
2. the states of the first case's symbolic code alone, `statesOf`, which a
   walk computes once (`K2`);
3. the facts walk's carry along the same steps (`factsStart`, `factsStep`),
   which decides cover at every ready strand of every machine (`K3`).

With `N` the machines of that execution, one walk of the 2595 machines of
measurement 2 is projected to take `W = K2 + 2595 × (K3 − K2) / N`, and the
two walks `2W`. Main's figures are those of the latest `proof.yml` run on
main before the probe: its `proof-build` and `proof-build-cached` stage
times and the runner's CPU class.

**Criterion, written before the run.** The whole walks are taken if main's
`proof-build` time plus `2W` is within that class's row of
`.github/time-budgets.txt` for `proof-build`, main's `proof-build-cached`
time plus `2W` within its row for `proof-build-cached`, and twice the
probe's peak memory, the base at its first reading and the growth from `K2`
to `K3` scaled by `2595 / N`, within the stage's memory limit, the runner's
memory less 2 GiB (`.github/proof-check.sh`), which the probe reads from
`/proc/meminfo`. The sum is conservative: the build runs modules at once,
and the two walks are in modules of their own. Otherwise the check is made
at arrivals only and carried to later machines by the frame lemma (#1197),
before the walks are written. The probe runs on the fast workflow's runner,
main's figures come from `proof.yml`'s; the probe's times are taken as they
are. A raise of a budget is the owner's decision.

**Results.** Each figure is one run of the fast workflow's `proof` check
on the commit named, the runner's CPU as `/proc/cpuinfo` gives it; the
memory is the probe process's `VmHWM` in GiB, 1.66 GiB after its imports.

| What | Commit, run | CPU | Time | Peak |
| --- | --- | --- | --- | --- |
| `K1`, the 28 steps of the first strand's path | `4e34d6427`, 49673839194 | EPYC 9V45 | 0.96 s | 1.79 |
| `K2`, the code, then its 24 states | same | same | 1.05 s, then 1.24 s | 1.82, then 1.84 |
| `K3`, the carry over 1 and 4 steps | same | same | 1.38 s, 1.88 s | 1.86, 1.92 |
| `K3` over 8 steps | `84adef4b2`, 49679391673 | Xeon 6975P-C | 2.65 s | 2.02 |
| `K3` over 16 steps | `7ec7cfbcf`, 49679395968 | Xeon 6973P-C | killed at the stage's limit, 13 653 MiB | |
| `K3` over the path's 28 steps, row names split structurally | `20703e2f0`, 49682404652 | EPYC 7763 | 5.0 s | 2.20 |
| The whole facts walk of the first case, 2595 machines, the same | `47b3cb449`, 49682406970 | EPYC 9V45 | 79.6 s | 11.32 |

Natively both facts walks, the first case's and the guarded division
variant's, are true over their 2595 machines with no problem
(`9e6cff465`, run 49676573600).

The kernel first did not reduce the walk: `decide +kernel` failed to reduce
it in 3.5 s (`9e6cff465`), a declaration of `walkOf firstCaseCode = true`
by `Eq.refl` was refused as a type mismatch in 3.4 s (`01d622ff0`, run
49679387184), and the carry over 16 steps ran out of memory. Asking the
kernel for each part of the facts step at each of the path's steps
(`FactsProbeSteps.lean`; `63eff517c`, run 49681220640) found the parts
equal to their native values to step 12 and the cover check's part
different from step 13 on, the started context's arrival at its atomic
block, the first state on the path with a row node, its guard's `!=`. A
row node's value reads the row's name with `rowKeyParts`, which split it by
`String.splitOn`; `decide +kernel` does not reduce `"!= x".splitOn " "`
either (`20703e2f0`, run 49682404652). With the split made by structural
recursion (`284a0f44f`, run 49682411564, proof and static checks green) the
parts at steps 13 to 15 are equal and the whole walk is proved (the last
two rows above). The earlier rows' times are of code that reaches no row
node.

**Verdict.** The criterion fails. One walk takes the kernel 79.6 s and
11.32 GiB on EPYC 9V45, about 31 ms and 3.8 MiB a machine; the two, the
guarded variant's having as many machines, take about 160 s, more than
that class's whole `proof-build-cached` row, 75 s, before main's own time,
and with main's build from nothing at 228 s on that class in run
48967373970 ([`LEAN-L2.md`](../spec-redesign/LEAN-L2.md), on an earlier
main) more than its `proof-build` row, 270 s. The engine's records keep no
proof stage's time, so main's stage times at this commit are not read here.
One walk's peak is 83% of the stage's memory limit on that runner,
13 935 MiB, so two walks cannot run at once, and one leaves about 2.3 GiB
for the modules the build runs beside it.

**The fallback.** `FactsProbeWalkWith.lean` runs the same walk with the
cover checked only for the strands that arrived at each step, what the
fallback checks, and with no cover checked, the records and witnesses
carried and each arrival's edge found:

| Walk | Commit, run | CPU | Time | Peak |
| --- | --- | --- | --- | --- |
| Cover at the strands that arrived | `5d34e826c`, 49683919188 | Xeon 6975P-C | 77.5 s | 10.05 |
| No cover, the carry and the edges | `ccd3c5864`, 49683920788 | EPYC 9V74 | 29.2 s | 4.91 |

Both are true natively and in the kernel. The CPUs differ from the whole
walk's, so the rows compare only roughly; they show the carry costing about
a third of the walk and the cover checks of the strands that arrived most
of the rest, which the fallback keeps. The fallback needs, besides, the
frame lemma's argument for the machines between arrivals. It fails the
criterion too.

## The route after measurement 4: a closure over distinct states

The question `facts_route` put measurement 4's numbers to the owner, and the
architect answered it for the owner: check each distinct state once and
prove that every execution's state is among them, with no budget raised.
The other question at that point was how to read the occurrence of `/`
that OP-17 judges from the division variant's state. The answer is
[`divisionSiteAt`](../../../proof/Whitefoot/FirstCaseDivisionFacts.lean).
It applies the acts leading up to the row, then reads the operands and the
facts available before the operation publishes its result.

Measurement 1's 48 "States" are pairs of step counts, not machines compared
whole. Main's closure (`WalkClosure.lean`) cannot gather the first case's
machines as it is, read from the code on the branch at `7410e636c`:

- `Machine.sameB` (lines 65-70) requires empty `walks`, and the first case's
  `shared_new` adds one (`Objects.lean:138`, `FirstCase.lean:150`);
  `Mode.sameB` (lines 42-46) declines every atomic statement, whose header's
  test is a function (`Step.lean:51-54`).
- `Machine.forget` (`Forget.lean:27-28`) zeroes step counts, which
  `stepArrivals` reads to tell which strand stepped.
- The arrival records are functions (`Arrivals.lean:120-127`).

A comparison that skips the header and the walks proves two machines equal
only where both carry the header and walks the code gives. Main's soundness
argument reads only the returned set (`closedUnder_reaches`, lines 230-244):
it finds a member equal to the real successor and checks that member's
steps. A member found by a comparison that skips functions is not known to
be reachable, so an invariant over reachable machines says nothing of it.
The closure therefore compares machines after normalizing them: each
atomic statement's header replaced by the one the code gives at its strand's
head frame, each walk by the code's walk. Two normalized machines that
compare alike are equal, whatever their origin; the invariant needed is
that normalizing a reachable machine changes nothing.

What on main already serves it:

- The atomic header the source rows give is built from the source, the
  point and the activation only; the reads before it do not enter it
  (`Rows.lean:1462-1482`).
- `RowFinishes` (`OwnProofs/Store.lean:147`) and `sourceRowWith_finishes`
  (`SourceRowsProof.lean:179`) prove a property of every control any source
  row can finish with, by one tactic over the row builders.
- `StepWalk` (`ConcurrencyProof/StepWalk.lean`) is the one walk over every
  kind of step that invariants instantiate. Its `create` obligation takes
  any walk and its `set` obligation any new record, so an invariant over the
  walks and headers needs those obligations told what the row's control
  carried.

## Measurement 5: how many distinct states the closure would check

Commit `c1be8cae6` recorded the question, comparison and criterion at
01:00:15 UTC on 2026-12-16, before the run.

**Question.** Over every interleaving of the first case and of the guarded
division variant, how many distinct keys do the nodes reach, a key being the
machine with its trace reduced to its external history and its step counts
kept, the arrival records read as a list, and the witnesses? How many
distinct transitions, a key and a strand with a step, leave them?

**Comparison.** A native probe walks each tree as measurement 1 does and
carries the facts walk's records and witnesses along each path. It compares
machines by every field but the atomic headers' tests and the walks, which
the code fixes (to be proved), and it counts nodes, keys and transitions in
each program.

**Criterion.** The closure is built only if the keys are at most 10% of the
nodes in each program; otherwise the numbers go to the owner. The
transitions are recorded for measurement 6 and decide nothing.

**Results.** At 01:53:34 UTC that day,
[CI job 153082554306](https://github.com/Ming-Research/Whitefoot/actions/runs/49696376601/job/153082554306)
printed both counts on `d359f81b1` (AMD EPYC 9V74). The temporary copy of
`first-case-walk/ClosureCounts.lean` in `proof/Fixtures/` reported each
count by throwing an error. The build exited 1.

| Program | Nodes | Depth | Machines | Keys | Keys, lists as sets | Transitions |
| --- | --- | --- | --- | --- | --- | --- |
| First case | 2595 | 28 | 83 | 113 | 83 | 163 |
| Guarded division variant | 2595 | 28 | 83 | 113 | 83 | 163 |

At every node of both trees the list records agreed with the walk's
records, and no node had a join that reduces into cells, so a comparison
that declines such joins loses nothing here.

**Verdict.** Each program had 113 keys for 2595 nodes (4.4%), below the
10% limit. The closure keeps records and witnesses in order, accounting
for 30 more keys than the comparison as sets.

At 02:24:57 UTC that day, commit `d0fb762ca` added both this results table
and the first implementation of `proof/Whitefoot/FactsClosure.lean`.
CI reported the counts before that commit. Committing both together missed
the separate requirement to commit the results before the implementation.

## The facts closure as built

`FactsClosure.lean` checks a set of keys, each the machine with its trace
reduced to its external history (`Machine.dropTrace`), the strands' counts
of steps kept, the records as a list (`Arrivals.lean`, changed in place) and
the witnesses. The question `split` (version 14) split out the comparison:
#1338 gives the normalization and the comparison, and this item's closure
takes them as parameters `fix` and `same` with three properties as
premises: keys `same` finds alike have one `fix`; `fix` keeps a trace it is
given; and `fix` leaves each machine an execution reaches as it is.

The plan's step lemma, that a step commutes with reducing the trace counts
kept (I3), is proved in a narrower form. Main's `stepBy_forget` gives the
step from the reduced machine up to its trace and counts. The counts agree
where the step left every other strand's record as it was (part L12's
`FrameStep.Rel`), began each strand it started with no step taken
(`FreshSteps`, a walk over every kind of step), and advanced the stepping
strand's count, which `OwnStep.Kept` gives where the strand's record changed
other than in its count. The closure checks the last at every edge it
takes (`stepVisible`): the step ended the execution, or the strand's frames,
pending steps (each by its kind and the place, object or activation it
names), completion, held objects or mode's shape changed. A program
with a step that changes only a count fails the check, which is sound and
names the edge. The general relation, a step from machines alike but for
their traces giving machines alike but for their traces, would need one more
instance of the walk in `StepCongr.lean`, with counts kept.

Measurement 4's walk, `factsWalk` and `FactsWalk.lean`, stood at
`3d4017055`; the closure replaced it, and the check of one step it shared
with the fixture's fold is `FactsStep.lean`.

### Controls before integrating the machine comparison

The [native probe at `5e5a08fb6`](https://github.com/Ming-Research/Whitefoot/actions/runs/49702959316/job/153104534609)
reported its readings by raising an error. With a temporary comparison
and the identity for normalization it found 113 keys and 163 edges for
each program. Both sets passed. Each of the six altered symbolic rules
failed. These readings identify points to check with #1338's comparison.
They give no proof that merging keys preserves coverage.

The [fold at `52d33be7b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49716605484/job/153149764819)
printed the first problems on two executions. For `guardInverted`,
`binderSwapped`, `noAtomic`, `notConsumed` and `boundAtStart` the first
point and text agreed with the probe on both executions. With `noLeave`,
both executions first found the stale value at the join's return
(`main [1, 0, 1]`, phase 6). The probe found it earlier, at the exit of
the parent's atomic statement (`main [1, 0, 2]`, phase 8). To check that
point, `throughChildWrite` leaves the parent there during the child's
first three steps. The parent is still ready when the child writes 2.
An arrival-only filter omits the parent on that step.

The same job printed the four prediction failures. Removing the guard
branch lost the child's nonzero fact. Swapping the binder edges lost
both comparisons with 1. Omitting scope ends retained both state roots.
Binding the result at the start introduced it before the join. At the
guarded division OP-17 accepted, then rejected `/defined` as unproved
when only the symbolic branch was removed. Commit `2629b167a` removed the
prints. The assertions remain in `Fixtures/FirstCaseStates.lean`.

## Measurement 6: what the kernel's closures cost

Written before the run, which waits for #1338's normalization and
comparison on main.

**Question.** Can the proof check carry the kernel's facts closures of the
first case and of the guarded division variant, each closed by
`decide +kernel` in a module of its own, within the proof stages' time
budgets and memory limit?

### Why the proposed baselines in `f09c826e9` fail

The checkout in [run 49703679436](https://github.com/Ming-Research/Whitefoot/actions/runs/49703679436/job/153107159903)
was `652b0155b`. Its wide rebuild took 241.5 s of 235 s on Xeon 8573C.
The three proposed baselines all have build exit status 1.
On [9V45](https://github.com/Ming-Research/Whitefoot/actions/runs/49701987091/job/153101335372)
the native probe reported its results by failing. The build took 232.0 s. On
[9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/49701335727/job/153099170511)
and [6975P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/49701333928/job/153099163935)
`Whitefoot.FactsClosure` failed to elaborate. The 104.1 s and 88.2 s builds
omit dependent modules. None of the three times establishes headroom.

The following runs precede both kernel closures. All four build commands
exited 0. The budgets in the table are the rows the driver applied.

| Checkout and proof job | CPU | Restored build | Modules to rebuild | Seconds / budget | Peak / limit (MiB) |
| --- | --- | --- | --- | --- | --- |
| [`96e158d42`](https://github.com/Ming-Research/Whitefoot/actions/runs/49707559983/job/153119847143) | 6975P-C | work, wide | 207 / 516 | 332.6 / 290 | 11 845 / 13 653 |
| [`52a3b330a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49709430321/job/153126044022) | 8573C | work, wide | 212 / 519 | 440.8 / 235 | 11 740 / 13 934 |
| [`541acdd63`](https://github.com/Ming-Research/Whitefoot/actions/runs/49711670098/job/153133453247) | 6975P-C | work, wide | 212 / 519 | 348.2 / 290 | 12 490 / 13 653 |
| [main `24767b6f2`](https://github.com/Ming-Research/Whitefoot/actions/runs/49708163415/job/153121829820) | 6975P-C | main, narrow | 128 / 512 | 220.1 / 100 | 3 269 / 13 653 |

`fast.yml` can restore a build kept for this work before it tries a
compatible build of main. `proof.yml` uses only main's builds. These times
show overruns before the probe. The rebuilds cover different modules and
do not isolate the cost of this change. A wide rebuild's budget is the
cold build's, but it still reuses modules. Treating its time as an upper
bound on a cold build has no support here.

In the `541acdd63` job, Lake built `Whitefoot.FirstCaseWalk` in 94 s and
`Whitefoot.OverlapCaseProof.Judged` in 67 s. Both import the changed
`Whitefoot.FirstCase`, the latter through `Whitefoot.OverlapCase`.
Unchanged file contents alone cannot rule out a cost to this work.

### Comparison and criterion fixed before the probe

Use the ordinary `proof` check of the integration with #1338 as the build
without the closures. The next change adds only the two proof modules,
their imports and temporary readings. Each module under
`proof/Whitefoot/FirstCaseProof/` closes its program's `factsCloses` by
`decide +kernel` with `envFreeNoCopies`, `Machine.sameKeyB` and
`Machine.fixUp (atomicHeaderAt firstCaseParams src) Owned.handles`.
Keep the lemmas for the composition. Remove the readings after the check
and record both commits before deriving the two programs' conclusions.

Use Lake's time for each newly built module, which includes elaboration.
With asynchronous elaboration off in the probe modules,
print the process's `VmHWM` immediately before and after its proof by
successful `#eval`. A successful build prints such output, for example
`Fixtures.OpFactTesting` in the `541acdd63` job. Require a fresh build of
both modules, both pairs of readings and build exit 0. A replay, a failed
command or a missing reading cannot supply the result.

For each build cite the job and checkout, CPU, restored key or cold start,
stage label and applied budget, elapsed time, exit status and cgroup peak
and limit. Record the driver's rebuild count and identify the modules Lake
built from the job log. Compare stage times only for the same base, Lean
configuration, CPU class, cache input and budget row with matching rebuilds
apart from the two modules and their importers. Otherwise report the
module times and both stage readings separately. Parallel jobs can overlap.
Neither their sum nor a different restore estimates a cold build.

1. Each process must peak at or below 4 GiB through its proof. The build
   must stay inside its cgroup limit. Also check the sum of the two increases
   in high-water marks against the least spare memory of the completed wide
   builds above and the integration build if wide. The smallest margin in
   the table is 1,163 MiB (13,653 less 12,490). This check screens for coincident
   growth. Only the cgroup reading measures the stage peak.
2. The complete build with both closures must fit the row the driver applies
   on its CPU. A baseline already over budget leaves no allowance for
   further time. It still permits checking the actual candidate. A smaller
   overrun also fails. Record only the build class observed. Check the
   final revision separately in `proof.yml` with its own restore and row.
   Its build must also fit its budget and memory limit.

For an overrun inspect the changed imports and slowest rebuilt modules,
fix an identified cost in this work and check the fix. If attribution is
unclear, repeat the affected check once on the same revision and retain
both readings. A different rebuild cannot clear the first by comparison.
Report a failed criterion with the figures to the owner before proceeding.
Leave the budget table unchanged.

### Integration without the two kernel closures

[Run 49718807457](https://github.com/Ming-Research/Whitefoot/actions/runs/49718807457/job/153157071765)
checked the short execution at `6f6e7b684` before #1338. The correct rules
passed. With `noLeave`, the fold caught the parent's stale root at phase 8
while only the child moved. Filtering to arrivals gave no problem.

After PR887, [the proof job on `84b326880`](https://github.com/Ming-Research/Whitefoot/actions/runs/49720813086/job/153163656504)
built the integration with main `10b380f59`. The five new arguments of
`StepWalk` give origins and modes. The proof that new strands have taken
zero steps needs only the strand list and records. The comparison, trace
and reachability properties in `MachineKey` and `FirstCaseProof.Fixed`
have the signatures above.

* AMD EPYC 7763, Lean 4.35.0, restore
  `fast-proof-v1-Linux-01e3f23741217a5447da694625317901ceeb856ae089fe9823062f9ab416dede-w1175-`.
  The driver projected 453 of 533 modules from 95 changed sources.
  The linked Lake log lists 450 fresh `Whitefoot` and `Fixtures` modules
  plus `Syntax`, `StandardAxioms`, `Theorems` and `Runs` (`Built` lines,
  excluding C objects and executables).
* `proof-build-cached-wide` exited 0 in 800.96 s against the 235 s
  `proof-build` row. Its peak was 12,081 of 13,935 MiB, leaving 1,854 MiB.
  The smallest margin remains 1,163 MiB. The job passed with overruns
  in that build and in `proof-runs` (60.3 of 45 s).
* Lake built `FactsClosure` in 2.1 s, `FirstCaseProof.Fixed` in 3.2 s,
  `FirstCaseDivisionFacts` in 20 s and `Fixtures.FirstCaseStates` in 8.3 s.
  The longest were `SyntaxProof.Select` (107 s), `FirstCaseWalk` (106 s)
  and `OverlapCaseProof.Judged` (76 s). The latter two depend on the
  changed `FirstCase`. This build gives no time allowance.

PR888 then changed the meaning of coverage. A relation frame may supply a
default for a value with no content. The divisor proof now uses an
unconditional type fact to establish content, checks that the root has
ordinary store agreement and uses only facts without a condition or a
result route. This changes the integration base before measuring the
closures.

### Results of measurement 6

Both kernel proofs passed. The complete builds exceeded their time
budgets on the first run and on the one repeat. The sum of the increases
in process high-water marks also exceeded the screening limit on both.

All three jobs below used Lean 4.35.0, four processors and the same work
cache key as `84b326880` above. Each ran `proof-build-cached-wide` against
its CPU's `proof-build` row. Each build exited 0. The links give the full
module lists in Lake's `Built` lines. The driver column gives the number
of changed sources since the restore and the projected rebuild. The Lake
column counts fresh Lean modules, excluding C objects, libraries,
executables and replayed messages.

| Checkout and proof job | CPU | Driver changed, rebuild | Lake | Seconds / budget | Cgroup peak / limit (MiB) |
| --- | --- | --- | --- | --- | --- |
| [`fa9837ad0` without closures](https://github.com/Ming-Research/Whitefoot/actions/runs/49723569049/job/153172671538) | EPYC 7763 | 140, 468 / 547 | 469 | 882.66 / 235 | 13,113 / 13,935 |
| [`a7eacd67c` with closures](https://github.com/Ming-Research/Whitefoot/actions/runs/49726164849/job/153181090794) | EPYC 9V45 | 146, 472 / 551 | 473 | 547.57 / 270 | 12,911 / 13,935 |
| [`a7eacd67c` repeated](https://github.com/Ming-Research/Whitefoot/actions/runs/49727784297/job/153186365725) | Xeon 6975P-C | 146, 472 / 551 | 473 | 585.60 / 290 | 12,704 / 13,653 |

The integration built 465 modules of `Whitefoot` and `Fixtures` plus
`Syntax`, `StandardAxioms`, `Theorems` and `Runs`. Both candidate runs
built that same set plus four modules. Two came from main moving from
`f04b26040` to `0df66baad` in `cd7113b15` (`Whitefoot.TypeProof.InstanceChecks`
and `Fixtures.EntryChecks`). The other two are the proofs below. The
candidate commit adds just those modules and their imports in
`Whitefoot.lean`. The different bases, module sets and processors preclude
attributing a stage time difference to the proofs. All three were restores.
The separate `proof-runs` stage took 64.40, 32.60 and 39.63 s respectively
against 45 s.

Lake built both modules under `Whitefoot.FirstCaseProof` in both candidate
jobs. Each ran `decide +kernel` with asynchronous elaboration off. The
readings are the successful prints around the proof during that build.
The later replays in the same jobs are excluded.

| Job | Module | Lake seconds | VmHWM before (KiB) | After (KiB) | Increase (KiB) |
| --- | --- | --- | --- | --- | --- |
| 153181090794 | FactsClosure | 14 | 1,798,804 | 4,064,992 | 2,266,188 |
| 153181090794 | DivisionClosure | 15 | 1,802,988 | 4,116,196 | 2,313,208 |
| 153186365725 | FactsClosure | 16 | 1,807,460 | 4,072,120 | 2,264,660 |
| 153186365725 | DivisionClosure | 16 | 1,807,944 | 4,121,152 | 2,313,208 |

The largest process peak was 4,121,152 KiB, below 4 GiB (4,194,304 KiB).
The two candidate stages had 1,024 and 949 MiB spare. The revised L8
integration left 822 MiB (13,935 less 13,113), reducing the earlier
1,163 MiB margin. The increases sum to 4,579,396 KiB (4,472.07 MiB)
and 4,577,868 KiB (4,470.57 MiB). Both exceed even the earlier margin.
The screen allows for the increases coinciding with another build's
peak. The cgroup measured the actual overlap in each job.

### Rebuild and overrun

The three longest modules in each of the three jobs were
`SyntaxProof.Select` (122, 81, 90 s), `FirstCaseWalk` (105, 80, 90 s)
and `OverlapCaseProof.Judged` (80, 61, 63 s). The latter two depend on
`FirstCase` and `Arrivals` changed here. All three also depend on
`Types` changed on main. None imports the two closure proofs.

Of the 473 fresh modules in either candidate job, 16 changed from
`0df66baad` and 128 more import them directly or transitively, following
the `import` lines in `a7eacd67c`. The two proofs and their importers
account for 89 of those 144, through the library root. The remaining 329
fresh modules have no import path to the changed files. An import path
alone cannot show which change required a rebuild. The work cache spans
changes on main as well. These readings identify no single change here
that would bring the stage inside its row.

Commit `7acd5ccf2` removed the temporary readings and the synchronous
elaboration setting, retaining both lemmas. Commit `748888090` recorded
these results before the four public statements were proved.

### Decision after measurement 6

The architect chose option 1 of `facts_limits` for the owner. The two
misses above remain recorded. Composition requires a passing fast proof
check and at most 4 GiB per closure process. The formal merge build must
fit its own CPU budget and actual memory limit. An overrun there goes
back to the owner. The budget table is unchanged. The fast runs cannot
establish the formal result.

### From the two closures to the whole statement

Each closure theorem states `closedFacts` of the keys listed along its tree
(`keysAlong`).
`factsClosure_covers` uses #1338's `fixUp_of_sameKeyB`, `fixUp_withTrace`
and the corresponding code's `CodeFixed` proof. For the first case
`firstCaseFacts_hold` supplies coverage and `firstCaseArrivalsCovered`
specializes it to arrivals. For the guarded division `closedFacts_noCopies`
uses the same keys. Together with coverage it supplies both premises of
`guardedDivisionDerived_of_covered`. The two results discharge the
remaining premises of `firstCaseWhole_of`.

The six altered rules use the same normalization, comparison and fuel as
the first case. Each must finish gathering keys and fail the check of a
ready strand at the first failing key. The fixture matches its strand,
point and full diagnostic with the first failure of `foldProblems`. It
uses `throughChildWrite` for `noLeave` and the first schedule for the
other five. An earlier failure of a node or outgoing edge fails the test.

### The composed proof and the six controls

The [fast proof job at `53e5012f4`](https://github.com/Ming-Research/Whitefoot/actions/runs/49731129879/job/153197244609)
built both closures, `FirstCaseWhole` and `Fixtures.FirstCaseStates`.
`StandardAxioms` checked 64,907 declarations against the three standard
axioms. The theorem table passed with the four rows proved. The monitor
reported zero problems over the two schedules. The closure and fold
agreed on the first failure in each control. The log gives the full text.

| Changed rule | Strand | Point and phase | First failure |
| --- | --- | --- | --- |
| `noLeave` | parent | `main [1, 0, 2]` 8 | The shared state no longer holds the parent's written value. |
| `guardInverted` | child | `wait_until_set [0, 0, 0]` 0 | The guard branch's fact is false. |
| `binderSwapped` | parent | `main [1, 0, 0]` 0 | The loop body's binder fact is false. |
| `noAtomic` | parent | `main [1, 0, 2, 0, 0]` 0 | The block entry has no state. |
| `notConsumed` | parent | `main [1, 0, 2]` 0 | The moved handle is absent. |
| `boundAtStart` | parent | `main [1, 0, 1]` 6 | The early result disagrees with the result at the join. |

This Xeon 6975P-C job restored the work cache named above. The driver
projected 475 of 554 modules from 149 changed sources. Lake built 476
Lean modules (the job's `Built` lines). The wide build exited 0 in
577.05 s against 290 s, peaking at 12,771 of 13,653 MiB. The longest
modules were again `SyntaxProof.Select` (90 s), `FirstCaseWalk` (89 s)
and `OverlapCaseProof.Judged` (64 s). The two closure modules took 13
and 14 s respectively for the case and the variant. This was a fast
check with a different rebuild set from measurement 6.

## Measurement 7: the closures on the corrected rows (#1942)

The rows now read and release the value an assignment displaces, take a
loop's exit in a step of its own, and release every live binding an edge
leaves. Each closure gathers 153 keys, where measurement 5 counted 113. The
criterion is the one the
[decision after measurement 6](#decision-after-measurement-6) set: at most
4 GiB (4,194,304 KiB) for each closure process, and a passing fast `proof`
check.

- **One check for each closure.** Both passed, over the limit: the processes
  peaked at 5,286,988 KiB for the first case and 5,347,388 KiB for the
  division ([run 51527227925](https://github.com/Ming-Research/Whitefoot/actions/runs/51527227925)).
- **Three parts for each closure.** A part gathers every key and checks those
  whose place in the list is its own, so each key is checked once and only
  the gathering repeats. The six processes peaked between 4,339,476 and
  4,397,516 KiB, still over
  ([run 51530520050](https://github.com/Ming-Research/Whitefoot/actions/runs/51530520050)).
- **Six parts for each closure.** Every process is within the limit, on an
  EPYC 7763
  ([run 51540100468](https://github.com/Ming-Research/Whitefoot/actions/runs/51540100468),
  commit `886772e89`):

| Part | First case (KiB) | Guarded division (KiB) |
| --- | --- | --- |
| 0 | 4,055,848 | 4,086,476 |
| 1 | 4,088,600 | 4,117,064 |
| 2 | 4,028,164 | 4,059,824 |
| 3 | 4,033,608 | 4,064,736 |
| 4 | 3,983,048 | 4,015,876 |
| 5 | 4,039,428 | 4,069,076 |
| Joining the parts | 1,868,876 | 1,868,472 |

Each figure is the peak of one `lake build` of the module with its imports
built. A part took 15.3 to 16.7 s. The largest leaves 77,240 KiB below the
limit, so a change that adds keys may need more parts.

The parts are `FactsPart0.lean` to `FactsPart5.lean` and
`DivisionPart0.lean` to `DivisionPart5.lean` under
[FirstCaseProof/](../../../proof/Whitefoot/FirstCaseProof/). Each imports the
one before it, so a build checks one part of a closure at a time.
Each part reads the keys along a literal tree, and `closedFacts_of_parts`
gives the whole check from them.

## Measurement 8: the parts with the real derivation (#1205)

The states of both closures are now computed with the real derivation and the
real theory step, where measurement 7 had an interval stand-in and an empty
theory step. The criterion is unchanged: at most 4 GiB (4,194,304 KiB) for
each closure process. The parts already read their keys along a literal tree.

Every process is within the limit
([run 51802912308](https://github.com/Ming-Research/Whitefoot/actions/runs/51802912308)).
Each figure is the peak of one `lake build` of the module with its imports
built, as in measurement 7. The first case ran on an EPYC 7763 and the
division on a Xeon 6973P-C.

| Part | First case (KiB) | Guarded division (KiB) |
| --- | --- | --- |
| 0 | 3,585,392 | 3,617,288 |
| 1 | 3,606,672 | 3,631,408 |
| 2 | 3,541,516 | 3,569,560 |
| 3 | 3,582,544 | 3,607,160 |
| 4 | 3,498,704 | 3,527,232 |
| 5 | 3,591,080 | 3,618,780 |
| Joining the parts | 1,916,832 | 1,917,140 |

A part took 9.3 to 12.3 s. The largest leaves 562,896 KiB below the limit.
Each part is 131,924 to 138,088 KiB above its figure with the stand-in and the
literal tree, in the `after` rows of
[timings.tsv](../../experiments/lean-slow-modules/timings.tsv). Those rows
were taken with `lake lean` on an earlier commit, so the difference need not
be the derivation's alone.

## Measurement 9: keys that tell which references are valid (#1880)

The first case's setting took every reference for valid. It now reads a digest
of the trace, `ValidityDigest`, which answers as the whole trace does
(`firstCase_readsTrace`). A key of the closure holds the digest beside the
machine, the arrival records and the witnesses, and an edge steps it by its own
events. The number of keys does not change: 153 with the digest and without
it, which a `#guard` of
[ValidityDigest.lean](../../../proof/Fixtures/ValidityDigest.lean) checks. The
criterion is unchanged: at most 4 GiB (4,194,304 KiB) for each closure process.

Every process is within the limit
([run 51888578285](https://github.com/Ming-Research/Whitefoot/actions/runs/51888578285)).
Each figure is the peak of one `lake build` of the module with its imports
built, as in measurements 7 and 8. The first case ran on a Xeon 6973P-C and the
division on an EPYC 9V45.

| Part | First case (KiB) | Guarded division (KiB) |
| --- | --- | --- |
| 0 | 3,623,504 | 3,655,416 |
| 1 | 3,655,280 | 3,682,160 |
| 2 | 3,579,812 | 3,608,376 |
| 3 | 3,620,696 | 3,649,376 |
| 4 | 3,534,768 | 3,563,400 |
| 5 | 3,633,008 | 3,667,812 |
| Joining the parts | 1,936,812 | 1,936,852 |

A part took 9.3 to 11.1 s. The largest leaves 512,144 KiB below the limit.
Each part is 36,064 to 50,752 KiB above its figure in measurement 8. Main also
changed between the two, so the difference need not be the digest's alone.
