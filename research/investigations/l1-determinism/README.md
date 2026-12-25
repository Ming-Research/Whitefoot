# Determinism of the machine of chapter 2: what part L1 can prove

Item 503 proves the statements of part L1 of the Lean model
(`proof/Whitefoot/Statements.lean`). Six were open at eb2fa8316. This record
holds what was asked of the largest, `InputsDetermineContexts`
(`proof/Whitefoot/Determinism.lean`), the sentence of EXEC-7 line 3 in
`spec/next/kernel-spec.md`, before any proof was written: whether it is true
as stated, which statement is, and how its proof divides; and how it was
proved.
It is a research record; it is deleted with `spec/next/` at the switch.

The Lean files the results name were checked beside this record and have
since moved into the proof library, where the build checks them:
`Scripts.lean` is `proof/Fixtures/Determinism.lean`, its tests now comparing
exactly what the statements of the library state; `Confluence.lean` is
`proof/Whitefoot/Confluence.lean`, whose `bisim` now takes good states; `Shape.lean` is `proof/Whitefoot/StepShape.lean`; and `Statement.lean`
became `InputsDetermineContexts` itself in `proof/Whitefoot/Determinism.lean`.

## Questions, and what would answer each either way

Written before the first check of the Lean files beside this one.

1. **Is the statement true as written?** The statement takes race freedom
   only of the two traces compared, and one trusted base. Two readings of the
   code say it is false: a step that is stuck in one interleaving leaves no
   event, and exhaustion is tested against every strand's step count.
   - Comparison: for each reading, one script and two schedules under one
     `Env` (`Scripts.lean`, sections 1 and 2). Both end in machines
     that are final, whose orders cover them and whose traces have no race.
   - The reading is confirmed when the two machines' observable behavior
     differs, and rejected when any `#guard` of its section fails: then the
     script does not meet the statement's premises or the machine gives one
     behavior.
2. **Is race freedom and stuck freedom under the given inputs enough?** A
   corrected statement could ask that no execution under the same `Env` has a
   race or a stuck strand.
   - Comparison: section 3, a script whose inputs name, in the order of shared
     effects, a strand that takes none. The premise is checked over every
     interleaving the inputs allow (`safe`).
   - Not enough when the section's guards hold: two final machines differ
     while `safe` holds under the inputs and fails once every order is
     allowed. Enough, as far as this script shows, when a guard fails.
3. **Is race freedom and stuck freedom over all orders enough for the machine
   as it is?** A call, a start and an overlapped run bind parameters with no
   access, and a return and a join remove an activation's bindings with none,
   so the trace records neither.
   - Comparison: section 4, a script in which a context reads a binding that
     a start binds. `safe` is checked with every order allowed.
   - Not enough when the section's guards hold: the context reads 1 in one
     execution and 7 in the other while `safe` holds. Then the machine needs a
     change before the statement can be proved. Enough, as far as this script
     shows, when a guard fails.
4. **What does the proof cost?** The proof planned is: two steps of different
   strands that the inputs both allow can be taken in either order (a local
   property of the machine), and from that alone two executions agree
   (`Confluence.lean`, which knows nothing of the machine).
   - `Confluence.lean` is the second half, written whole. It answers whether
     the argument goes through with an equivalence of machines in place of
     equality, and what it costs in lines and in rounds of checking.
   - `Shape.lean` proves two of the small statements, `StopsPartition` and
     `AllocationTotal`, from one lemma on the shape of a step. It gauges what
     a case split over the machine's step function costs.
   - Each file is checked by the pinned Lean against the built library. A
     trial counts when the file checks with no `sorry`; the record gives its
     lines and the number of checks it took.

Written after the checks of questions 1 to 4, before the checks of 5 and 6.

5. **Does a step that makes no access and takes no place in an order commute
   with the others?** A share and the begin of an atomic statement give an
   object a further handle with no access, and the end of an object's last
   handle owes its end of life. Reading says that beside the end of the last
   handle the two orders give two states, and that the stuck strand that shows
   the code unsafe comes a step later, after the end of life.
   - Comparison: section 6, at the state where one strand is about to end the
     last handle and another to share the object.
   - The reading is confirmed when the section's guards hold on the machine of
     af4e959b7, and rejected when one fails. If confirmed, the proof of the
     local property would have to look two steps ahead; the change tried is
     that a share and the begin of an atomic statement are defined only for an
     object that has a handle that has not ended, after which the share must
     be stuck at the step after the end of the handle.
6. **Does the argument go through for executions that an end cuts short?**
   `finalsAgree` of `Confluence.lean` compares executions that stop where no
   strand has a step. An end of the execution leaves the other strands with
   steps they never take.
   - Comparison: `executionsAgree`, the same file's second part, from a list
     of properties of the steps that end an execution (`Ending`).
   - The trial counts when the file checks with no `sorry`; the fields of
     `Commuting` and `Ending` are then the lemmas on the machine that the
     proof divides into.

## Results

Each result names the commit whose check gave it; the temporary workflow
`tmp-l1-research` checked each file with the Lean that `proof/lean-toolchain`
pins, against the library built at that commit.

1. **The statement is false as written.** At 7208ddf56, on the machine of
   eb2fa8316, every guard of sections 1 and 2 held. In section 1 one execution
   ends with status 4 and the other never ends, a strand of it stuck at a read
   of a place the other strand consumed first; in section 2 one ends with
   status 3 and the other stops for exhaustion. In each, both machines are
   final, their orders cover them, and neither trace has a race.
2. **Safety under the given inputs is not enough.** Every guard of section 3
   held at 7208ddf56: two final machines differ, no execution under the inputs
   has a stuck strand or a race, and with every order allowed one has a race.
   The premise has to be taken over every order.
3. **Safety over all orders was not enough for the machine of eb2fa8316.** The
   guards of section 4 as first written held at 7208ddf56 and 801213402: a
   context read 1 in one execution and 7 in the other, and no interleaving had
   a stuck strand or a race. af4e959b7 changes the machine: a binding exists
   from the step that begins its activation to the step that ends it, and an
   access of a place whose root does not exist is not defined. On it the
   section's root context is stuck at its first step, the script that reads a
   parameter after its start (`boundThenRead`) gives one behavior, and the
   stages of `proof.yml`'s job pass: 47 of 47 run cases end with their
   expected exit status and 43 of 43 accept cases reach no stuck stop.
4. **The local properties hold on the fixture scripts** (section 5, at
   af4e959b7). For each script, under the orders of the interpreter's
   execution and over every interleaving they allow, the final machines agree
   and, at every state, two steps of different strands commute and a step that
   ends the execution stays the same step after another strand's step.

   | script | states | pairs of steps compared | final states |
   |---|---|---|---|
   | `twoClaims` | 16 | 8 | 1 |
   | `reduction` | 14 | 8 | 1 |
   | `frozenLastHandle` | 25 | 20 | 1 |
   | `closeDuringStatement` | 18 | 6 | 1 |
   | `twoHandlesInOne` | 23 | 14 | 1 |
   | `endCutsShort` | 3 | 0 | 1 |
   | `Orders.twoStatements` | 28 | 18 | 1 |
   | `boundThenRead` | 11 | 4 | 4 |

   The four final states of `boundThenRead` differ in how far the contexts
   had got when the end cut them short, and agree as the statement asks. The
   controls fail as they should: the final machines of section 1's script
   differ, and `racing` and `racingEnd` do not commute. Eight scripts are a
   test of the properties, not their proof.

   Until 04fa4df05 the tests were weaker than the properties: `same` did not
   compare the activations that exist, `endKeptAt` compared the status of the
   end alone, and the environment with every order open kept the trusted
   base's exhaustion. At 04fa4df05 `same` compares the activations,
   `endKeptAt` also the external history and the ending strand's events, as
   `kept` of `Ending` states, and that environment reports no exhaustion, as
   `Env.unordered` does. Every guard holds and the table's counts are the
   same (run 47813818431).
5. **The checks detect a wrong outcome and a wrong proof.** At 801213402 two
   files held a guard on an outcome the machine does not give and a proof of a
   property that does not hold; both failed their checks, and af4e959b7
   removed them.
6. **Cost of the trials.** The first part of `Confluence.lean` (192 lines,
   through `finalsAgree`) and `Shape.lean` (96 lines, `StopsPartition` and
   `AllocationTotal` from one lemma on the shape of a step) each checked at
   the first check, at 7208ddf56, in about a second.

7. **A share did not commute with the end of a last handle.** On the machine
   of f33222b66 the guards of section 6 as first written held: where one
   strand is about to end an object's last handle and another to share the
   object, both steps are allowed, no strand is stuck there or after the end
   of the handle, the two orders give two states, and the share is stuck only
   after the end of life, a step later. 53a1a381e changes the machine: a share
   and the begin of an atomic statement are defined only for an object that
   has a handle that has not ended. On it the share is stuck at the step
   after the end of the handle, and the stages of `proof.yml`'s job pass as
   in result 3.

8. **The argument covers executions that an end cuts short.**
   `Confluence.lean` (392 lines, no `sorry`) checked at 07e567275, at its
   second check; the first, at f33222b66, failed on the names of two
   variables in the last proof. `executionsAgree` takes the properties of
   `Commuting` and `Ending` and nothing else of the machine. `Statement.lean`
   checked at the same commit.

9. **Check times**, on GitHub-hosted `ubuntu-24.04` runners, whose speed
   differs from run to run: `lake exe runs` took 10.61 s at 04fa4df05 and
   16.02 s at c930e3c8d.
   - At c930e3c8d (run 47814804400), the stages of `proof.yml`'s job in its
     order, from a checkout with nothing built: `lake exe coverage` 3.40 s,
     the one cold `lake build` 70.85 s, `lake exe theorems` 0.70 s,
     `lake exe conformance` 5.11 s, `lake exe runs` 16.02 s; then
     `Scripts.lean` 2.70 s, `Confluence.lean` 1.10 s, `Shape.lean` 1.20 s and
     `Statement.lean` 0.70 s. The stage `proof-build` of `proof.yml` is that
     `lake build`, and its budget is 95 s.
   - At 07e567275 (run 47807371364) the build was taken in two parts,
     `lake build Whitefoot MachineFixtures` 21.03 s and then the rest of
     `lake build` 62.34 s, which is not the time of the one build.
   - At d39032655 (run 47827175440), with the files moved into the library
     and its fixtures, the same stages in the same order: `lake exe coverage`
     3.30 s, the one cold `lake build` 72.06 s, `lake exe theorems` 0.70 s,
     `lake exe conformance` 5.01 s, `lake exe runs` 16.22 s. Lake reports
     `Fixtures.Determinism` 4.9 s, `Whitefoot.StepShape` 1.5 s and
     `Whitefoot.Determinism` 0.98 s of the build, which runs its modules in
     parallel.

## What follows

### The statement

`Statement.lean` states the sentence as `InputsDetermineContextsOfSafeCode`.
Against `InputsDetermineContexts` it differs in three premises:

- `SafeRuns c env` in place of race freedom of the two traces: no execution
  has a stuck strand or a race, taken over every order of the inputs and with
  a trusted base that reports no exhaustion (`Env.unordered`). Results 1 and 2
  give the two grounds: a step that is stuck in one interleaving leaves no
  event, and an order can keep the racing step from ever executing. This is
  what SAFE-1 and SAFE-3 state of an accepted program.
- Neither execution meets resource exhaustion (`MeetsExhaustion`). An
  execution that meets none is an execution under a trusted base that reports
  none, so the proof needs no exhaustion at all.
- Race freedom of the two traces is no longer a premise: `SafeRuns` gives it.

The premises that #779 added (`StrandsKeepApart`) are under
[What compares two machines](#what-compares-two-machines-and-what-does-not-hold).

EXEC-7 line 3 of `spec/next/kernel-spec.md` stated the sentence with no
premise and needed the same three. EXEC-2 needed the sentence result 3 added
to the machine: a binding exists from the step that begins its activation to
the step that ends it. Item 503 made both changes to the draft, and
`InputsDetermineContexts` now has the premises of
`InputsDetermineContextsOfSafeCode`.

### The two changes of the machine

Both were made on item 503's branch, with the stages of `proof.yml`'s job
passing on each (results 3 and 7), and merge with it.

- A binding exists while its activation does. Without it a call, a start and
  a return change bindings with no access, which no race and no stuck strand
  shows.
- A share and the begin of an atomic statement are defined only for an object
  that has a handle that has not ended. Without it the proof of the local
  property has to look two steps ahead (result 7); with it, an object whose
  last handle has ended gets no further handle, so its end of life comes once.

### How the proof divides

`executionsAgree` is instantiated with a machine for a state and a source for
a label: a strand, or one of the host's steps, the production of a strand's
outcome or the termination, which part L6 added to the machine (`StepSource`). A
step (`step`) is a step of the source that the inputs allow, that
leaves the execution not ended and that the orders still cover; a step that
ends the execution (`halt`) is one that the orders still cover; two machines
are equivalent (`eqv`) when they hold the same value at each root, the same
activations, objects and strands whatever the order of their lists, the same
counts and end, the same external history and the same events of each strand,
the roots a scope's end names in any order
(`Machine.Same`, which `same` of the fixture tests); a machine is good when an execution with every
order open reaches it and the code's executions are safe; `ev` is
`sourceEvents`, a strand's own events (`strandEvents`) and none for the
host's steps, whose events the external history holds; `out` is `observable`
and `comp` is `SourceCompleted`, which only a strand that completed is. Each field
is then a lemma on the machine. `proof/Whitefoot/Determinism.lean` makes this
instantiation (`innerStep`, `endStep`, `Machine.Same`, `Good`), and the last
column names the statement of the library each field became, or the theorem
there that proves it:

| Field | Lemma on the machine | Rests on | In the library |
|---|---|---|---|
| `refl`, `symm`, `trans` | the equivalence is one | its definition | proved, `Machine.Same.refl`, `.symm`, `.trans` |
| `bisim`, `haltEqv`, `evEqv`, `outEqv` | a step from an equivalent machine gives an equivalent machine | every function of the machine reads a list only through a lookup by identity | proved, `sameRespectsSteps`; `evEqv` and `outEqv` follow from `Machine.Same` |
| `goodStep` | a step keeps a machine reachable | an execution under the inputs is one with every order open | proved, `openOrdersAllowEveryStep` (`OpenOrders.lean`) |
| `diamond` | two steps of different strands commute | below | proved, `stepsCommute` |
| `kept` | a step that ends the execution is the same step after another strand's step | as `diamond`; the other step takes no host effect, the next place of that order being the end's | proved, `endIsKept` |
| `oneEnd` | one strand at most can end the execution | both ends would take the same place of the order of host effects, whose entries name origins, and no two strands run in one origin | proved, `oneEndInTurn` |
| `exclusive` | a strand's next step ends the execution or does not | the step function | proved, `innerStep_of_endStep` |
| `evStep`, `evHalt` | a step adds events to its own strand only | every event carries the strand whose step made it | proved, `eventsStayWithTheirStrand` |
| `compStops`, `compStep`, `compHalt` | a completed strand takes no step and stays completed | the step function | `compStops` proved, `stepAt_completed`; `compStep` and `compHalt` proved, `completedStays` |

Two statements of the library are no field. `OrdersStayCovered` lets an
execution whose end the orders cover be read as a path of these steps, each
covered (proved, `ordersStayCovered`); `ReachableWellFormed` states the
invariants of identity. The proof of `SameRespectsSteps` cites two of them, that
no root and no strand is listed twice.
`inputsDetermineContexts_of` proves `InputsDetermineContexts` from the
statements of this column, and `inputsDetermineContexts`
(`ConcurrencyProof/KeptEnds.lean`) is that theorem with each of them proved.

`diamond` is the large one. The reading of the code that the proof began from,
before any Lean, was this ([How the two were proved](#how-the-two-were-proved)
says what was proved): a step
of strand `a` reads what a step of another strand `b` changes only through
these, and each is closed at a good machine by one step of look-ahead.

- The store, through accesses. In the execution that takes `a`'s step and
  then `b`'s, no event of one happens before an event of the other: the five
  orders cross from one strand to another only at a start, a join, two shared
  effects, the completion of a statement before the next takes effect, and
  the end of a handle before the end of life, and each of these keeps one of
  the two steps from being allowed. Two accesses that conflict would be a
  race, so `b`'s row reads the values it read before `a`'s step and makes the
  same accesses, and writes of places that do not overlap commute.
- The store, without an access: the begin and the end of an activation. An
  access of a binding of an activation that the other step begins is stuck
  before that step, and of one it ends, after it.
- The objects. Two ends of handles of one object take the same place of the
  object's order. A share or the begin of a statement beside the end of the
  last handle is stuck after it (result 7). An end of life is owed only when
  no handle is left, so no other step on the object is defined beside it.
- The strands. A join reads whether its strands completed, which no step
  undoes; a statement takes effect only when no other strand holds its
  objects, and a strand comes to hold one only by a shared effect, which the
  order of shared effects places.
- The counts of ordered effects. Two steps that take a place in the same
  order are not both allowed while the order covers them.
- New identities. A strand's identity extends its starter's, and an object's
  and an activation's are their strand's and a count, so two steps make
  different ones. This is the invariant `CreationFresh` needs as well.

The other five statements of the part divide from this one. `Shape.lean`
proves `StopsPartition` and `AllocationTotal` (now `StepShape.lean`). `HappensBeforeStrict` needs
the loop of `reachFrom` characterized as the closure of `direct`, which the
first item above uses too. It speaks of a trace alone: its proof depends on no
step of the machine, and of `direct` only on each order running forward, so
it can be written beside every other part, and a new kind of event does not
reach it (the plans of items 492, 494 and 500, read on 2026-12-07, name none
of `reachFrom`, `direct` and `HappensBefore`). That characterization is now
`hb_iff_transGen` of `proof/Whitefoot/HappensBefore.lean`, which proves
`HappensBeforeStrict` from it. `CreationFresh` and
`EndOfLifeOnce` are invariants of every reachable machine, of the kind
`diamond` uses.

### What compares two machines, and what does not hold

Two of these statements were false of the machine as first stated, each
shown by a script of `Fixtures/Determinism.lean`, and four more causes made
`InputsDetermineContexts` or `StepsCommute` false. At a53f7dfd2, where `same` compared as
`Machine.Same` then did, exactly the three guards of the first two rows failed
(run 51389715954).

| Script | What it shows | Settled by |
|---|---|---|
| `membersWriteBindings` (section 7) | Two overlapped members each write a binding of their starter; which wrote first orders the store's roots, and the end of the starter's activation lists its roots in that order. The two machines were the same and their next step gave events that differed, against `SameRespectsSteps`; the two executions ended with events that differed, against `InputsDetermineContexts`. | Events are compared up to the order of the roots a scope's end names (`EventsAlike`, `Event.shape`) |
| `walkByWord` (section 7) | The value a context reads chooses the walk an object's creation gives. No event of the creation records it, so the two machines were the same, and the ends of life they reached released the object's handles in different orders, against `SameRespectsSteps`. | `Machine.Same` compares each object's walk |
| `foreignScopeEnd` (removed) | A scope exit names a binding of another strand's activation; whether that activation's return still ends the binding depends on which came first. | A scope exit lists binding names, which are of the running activation (#1959), so the script can no longer be written |
| `guardReadsAgain` (section 8) | A guard whose test was false reads its words again after another strand's claim, by a step no input orders, so how often it reads a word differs. | A premise: no guard names a one-word cell (`GuardsNameNoWord`) |
| `writeBesideScopeEnd` (section 8) | A context started with a reference writes a binding while the starter ends the binding's scope. A scope's end is no access, so there is no race; whether the starter's return ends the binding once more depends on which came first. | A premise: a start passes only values (`StartArgsAreValues`) |
| `membersCross` (section 9) | Once the host's termination is due no strand's host effect has a turn. Of two members that race, the one that steps second reads what the first wrote, goes on to a host call and has no step; its accesses never show, so `SafeRuns` held and the steps did not commute. | `SafeRuns` is asked under the environment without the host's termination (`Env.unterminated`) |

The scripts of section 8 are code no source has: SHARE-2 gives a guard the
state of its object alone, and WAIT-3 passes a started context values. So the
machine and the specification stay as they are, and the statements take what
accepted code keeps (`StrandsKeepApart`):

- `values` and `guards`, the two premises above, are theorems of every
  `SiteCode` (`siteCode_startArgsAreValues`, `siteCode_guardsNameNoWord`);
- `places`: each step names only places its frame may name (`RowsStayLocalIn`),
  which part L12's statements take too. Without it a context may reach another
  strand's binding with no reference to it;
- `counted` and `stored`: a live object's count is the number of handles held
  (`HandlesCountedIn`), and a stored handle names a live object
  (`StoredHandlesLive`). The proof reads from them that an object a step uses
  through a handle keeps one after the other step. No script is known that
  shows the statement false without them.

All five are asked, as `SafeRuns` is, at the machines of executions with every
order open that the host does not terminate. The executions the statement
compares may be ones it terminates. The other choices were to have the machine
stop at such code, which gives it checks the language does not have, and to
compare neither scope ends nor how often a guard reads, which says less.

`Machine.Same` is part L12's `Machine.Alike` with an equal external history,
so part L1 and part L12's exchange of steps compare machines by one relation
(`Alike.lean`). A step from two related machines is compared once:
`StepCongr.lean` walks the step function for any relation that gives each
read a step makes and is kept by each operation a step is made of
(`Congr`). Its users give it a relation:

- `ForgetProof.lean`, machines equal but for what is set aside, for
  `StepsIgnoreTraceAndCounts` and the walks of the first concurrent case;
- `ConcurrencyProof/AlikeProof.lean`, alike machines, for `SameRespectsSteps`
  and `AlikeRespectsSteps`;
- `ConcurrencyProof/DeterminismSteps.lean`, a machine and itself, with what
  the step has kept of the machine it began at, for
  `EventsStayWithTheirStrand`, `CompletedStays` and `OrdersStayCovered`.

`OneEndInTurn` also takes that no two strands of a reached machine run in one
origin (`ConcurrencyProof/StrandOrigins.lean`).

### How the two were proved

The files are in `proof/Whitefoot/ConcurrencyProof/`. Take two steps that the
inputs both allow at one machine.

1. **Which is taken second** (`CommutingSteps.lean`). Safety gives a race, or a
   stuck strand, only in an execution that takes one step and then the other.
   So the one taken second must still have a step after the first. The point of
   an atomic statement is taken first, since its guard may be false after the
   other step; else the host's production is, since it may have no step where
   a write is undone; else the step with no shared effect is.
2. **The second does not depend on the first** (`StepAfter.lean`,
   `StepsPass.lean`). None of the five orders leads from an event of the first
   to one of the second, so accesses of the two that conflict would be a race.
   Neither creates an object the other uses or ends its life
   (`UseSources.lean`), and neither names a binding of the other's activations
   (`ForeignNames.lean`, which is where `values` and `places` are used). A
   point's guard reads only what its events show (`GuardPoints.lean`, where
   `guards` is used).
3. **Both orders are taken.** The frame lemma of part L12
(`frameRepeatsRecounted`)    takes the second step back to the first machine, and the exchange that part
   L12 proved for steps beside cleanup (`DrainedSquare.square`) gives the two
   orders and machines alike but for who owes an object's end of life. An
   object both steps use has a handle after both, so no such end is owed and
   the machines are alike.
4. **The turns** (`TakenTurns.lean`). Of two steps the inputs allow, one at most
   takes a place in the order of shared effects, of host effects, of ends, or of
   one object's handle ends. So each is in its turn after the other, and the
   external histories are equal.

For `EndIsKept` (`KeptEnds.lean`) the ending step of a strand is a row and is
taken second. Its row may have shared effects only where the other step has
none: the row runs alike from both stores up to the first place they disagree
on (`RowSplits.lean`), and that access would race. The host's termination reads
nothing a strand writes, and stays due.

### Alternatives for the equivalence, not taken

Two would leave events compared exactly. The machine could sort the roots
before a scope's end lists them. It would then record an order that no rule
gives, for the sake of the theorem, `Machine.Same` and `Machine.Alike` would
stay two relations, and the order an object's walk releases handles in would
still need a comparison of its own. The other is a state whose lists are all
kept sorted, as follows.

The equivalence `eqv` and the lemmas of the row `bisim` exist because the
machine keeps its roots, activations, objects and strands in lists whose order
follows the interleaving: `setRoot` puts a root at the front, and `create` and
a start append. No rule gives that order a meaning. No step reads the trace,
which `emit` alone changes, and every read of those lists in the step function
is a `find?`, an `any`, a `contains` or a `filter`. A state kept in a
canonical form, in which equal lookups mean equal states, would make `eqv`
equality apart from the trace: `bisim` would need no proof, a later change of
a function of the machine would owe no lemma beside it, and `bisim` would need
no `good`.

It was not taken. Its costs, read from the code: it rewrites the functions of
`Store.lean`, `Objects.lean` and `Interpreter.lean` that hold these lists; the
interpreter's `pick` takes the first strand in the order of the list, so a
fixture that guards an exact trace may change; and `CreationFresh` is stated
of the list of objects, where it would have to be stated of the step that
creates one. The proofs already built on the lists, about 48,000 lines, would
be redone. The proof of `bisim` by one walk over the step function costs
less, and the walk also serves the other statements above.

### What is not shown

That `places`, `counted` and `stored` hold of every accepted program is part
L4's to prove, and that no execution of one has a stuck strand or a race is the
safety statements'. Whether the determinism statement needs `counted` and
`stored` at all is not known.
