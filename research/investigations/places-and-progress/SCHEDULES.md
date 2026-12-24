# Schedules of the first concurrent program on the interpreter

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Open obligations](PROGRESS.md) · [Prediction](PREDICTION.md)

This record runs the draft's machine
([`Interpreter.lean`](../../../proof/Whitefoot/Interpreter.lean)) on
[the block-end case](../../../tests/programs/bound_context_block_end.wf) and
[the full queue](../../../tests/programs/deadlock_loop_join.wf) under chosen
schedules and input orders. Its probes are the `#guard`s of
[`BoundContextSchedules.lean`](../../../proof/Fixtures/BoundContextSchedules.lean),
which `proof.yml` builds. The probes show what the machine tells apart. They
prove nothing about the source program: each script is transcribed from the
source by hand, so a script can place a join where the source rules would not.

## Expectations derived from the draft

This section was written and committed before the probes first ran. Each
expectation is a source reading of `spec/next/kernel-spec.md` at base
revision `5e92af0d497788ee1fd969f7f9600074655a0fdc`.

**Where the join is.** In the loop body, the statement after
`let pending = spawn wait_until_set(...)` is the atomic statement that writes
1. It does not name `pending`, and it contains no edge that leaves the block.
By WAIT-3 the starter joins the started strand at the body's end: after the
write of 1 and before the back edge to the loop header. The compiler's
lowering test
`an_unused_bound_context_awaits_after_the_atomic_statement_at_block_end`
puts the await in the same place.

**The two schedules.** The child's statement has a guard, the cell is not 0.
Under SHARE-3 a statement that has begun waits while its guard is false, and
under WAIT-2 that is a legal wait.

1. If the child begins its statement before the parent's write, it waits
   while the cell holds 0. It takes effect after the parent's statement, sees
   1 and writes 2. The cell holds 0, then 1, then 2. The join completes and
   the program ends with status 0.
2. If the parent writes 1 before the child begins, the child never waits.
   The cell again holds 0, 1, 2, and the program ends with status 0.

Every interleaving ends with status 0. The parent's point must precede the
child's, because the guard is false before it, so the only shared-effect
order that an execution follows is "parent, then child". The other order,
"child, then parent", asks for a point that no execution reaches.

**Early join.** Move only the join before the parent's atomic statement. The
parent then waits for the child, and the child waits for a guard that only
the parent's later write can make true. Both waits are legal (WAIT-2), no
host operation is outstanding, and no step is possible. EXEC-8 says such an
execution takes no further step and does not complete. So the join never
completes. Repeating that final machine for ever satisfies the
interpreter's `Fair`, because no strand can step at any point.

**Late join.** Add an atomic read of the cell after the loop and exit with
the value read.

- With the join where WAIT-3 puts it, the child has completed before the
  read, so every interleaving exits with 2.
- With the join deferred to the function's exit, the read can come before
  the child's statement (exit 1) or after it (exit 2).

The three points occur in the orders "write, child, read" and "write, read,
child". Only the first is followable with the correct join. Both are
followable with the late one.

**An order no execution follows.** EXEC-7 makes the total order of shared
effects an input and does not say that an execution must be able to follow
it. Under the order "child, then parent", the child's guard is false and the
parent's point is not its turn. The machine stops with the parent's step
defined but out of turn. That is a different stop from a deadlock, where
every strand waits legally. WAIT-2 promises that the parent's statement,
which has begun and has no guard, eventually takes effect. The input forbids
it, so the promise and the input conflict. The model already has an order
that gives a turn to a strand that does not exist (section 3 of
[`Fixtures/Determinism.lean`](../../../proof/Fixtures/Determinism.lean)),
and the doc comment of `InputsDetermineContexts` in
[`Statements.lean`](../../../proof/Whitefoot/Statements.lean) says an order
can keep a racing step from ever executing. Two things are new here: the
strands the order names exist and have begun their statements, and the
conflict is with WAIT-2's progress promise.

**Repeated contention.** Strand A loops for ever, each round an unguarded
atomic statement on S. Strand B has begun one unguarded statement on S.

- In the first variant each round of A also makes a waiting host call, so A
  plainly reaches a legal wait every round and WAIT-2's premise holds.
  WAIT-2 then promises that B's statement takes effect. Decision
  begun-statement-eventually-takes-effect refused withholding exactly this.
- The interpreter's `Fair` only asks that a strand able to step either step
  or later become unable to. B is unable whenever A holds S. A schedule that
  never picks B is therefore fair, and B never takes effect.
- In the second variant A's rounds are atomic statements only. Whether a
  statement that begins and takes effect at once counts as "reaching a legal
  wait" decides whether WAIT-2's premise holds, so the draft's wording is
  ambiguous there.

**Full queue.** The producer puts 9 items into a ring of 8, and the starter
joins it at the loop body's end, before the consumer is started. Every
interleaving stops with the producer waiting at its guard with 8 items, the
starter waiting at the join, and the consumer not started. EXEC-8 admits this
stop, and an implementation may report it. The compiler test
`a_deadlock_report_names_the_guard_and_the_implicit_loop_join` reports
exactly these two waits. With a ring of 9 the program ends with status 0.

**Transcription.** The probes write the ring as its length alone, the only
part its guards read. They write each loop with an explicit index, a header
that reads it, and an increment, so the back edge shows in the trace.

## Results

Every probe ran in the `proof` check of commit `87580e589` (fast workflow
run 49451314506; the whole `proof` job took 75 s). Each `#guard` named below
holds there. Every expectation above held, and no probe contradicted the
draft or the expectations.

| Case | What the probe shows | Class |
| --- | --- | --- |
| Join position | The scripts put the join where WAIT-3 puts it | Source reading |
| Schedule 1 | The child steps whenever it can. At one machine it waits at its statement while the cell holds 0 and the parent can step. The cell then holds 0, 1, 2, the child's statement takes effect after the parent's, and the run ends with status 0 | Run |
| Schedule 2 | The parent steps whenever it can. Its statement takes effect before the child's begins, the child never waits, the cell holds 0, 1, 2, and the run ends with status 0 | Run |
| Every interleaving | Every final machine ends with status 0, and in each the join precedes the loop's last header test | Run, over all interleavings (`explore`) |
| Early join | Every interleaving stops with the root waiting at the join and the child at its guard. No strand has a step, and every strand waits legally. Both shared orders give the same stop | Run |
| Early join is fair | A final machine repeated for ever is a `Fair` execution under every schedule (`fair_of_final`). That the early-join machine is final is the run above. Together they give a fair execution whose join never completes | The implication is Lean-proved; its premise for this machine is a run |
| Late join | With the join at the loop body's end every interleaving exits with 2. With the join deferred to the exit, the interleavings exit with 1 and with 2, and the join comes after the loop's last header test | Run, over all interleavings |
| Orders | blockEnd: "parent, child" ends with status 0, and "child, parent" is barred, the parent's step defined but out of turn. readAfter with the join in place: only "write, child, read" ends (with 2), and the two other orders are barred. The barred stop and the early join's stop are told apart both ways | Run; the table covers every execution only through `InputsDetermineContexts`, which is open |
| Contention | In both variants, over at least five whole rounds of A, B's statement can take effect at some machine and cannot at a later one in every round. B never takes effect, and from the second round on each round starts in the same machine apart from counters no step reads | Run over a finite prefix |
| Full queue | Every interleaving stops with the root waiting at the loop's join, the producer at its guard with 8 items, the consumer never started, and every strand waiting legally. With room for 9 items the program ends with status 0 | Run, over all interleavings |
| Axioms | `fair_of_final`, `stepBy_of_absent` and `final_of_isFinal` use no axiom beyond Lean's standard three. `proof/StandardAxioms.lean` checks this for every declaration of the models and their fixtures | Lean-checked |

The exhaustive results (`explore` over every interleaving) rest on no
premise beyond the transcription. Only the order tables' claim to cover
every execution rests on `InputsDetermineContexts`, which
[`theorems.txt`](../../../proof/Whitefoot/theorems.txt) lists as open. The
tables do not need that claim to show that some orders are barred.

## Findings

These go to the item that states the top proposition and its shared
interface (#1172), as the owner chose. This work changes neither the model
nor the draft.

1. **`Fair` is weaker than WAIT-2.** The witness is the contention script
   whose rounds include a waiting host call. A therefore reaches a legal wait
   in every round, so WAIT-2's premise holds, and WAIT-2 promises that B's
   statement, which has begun and has no guard, eventually takes effect.
   The machine has a schedule under which B never takes effect while
   `Fair`'s clause holds at every point: B can step only while A does not
   hold the object, and it loses that ability again before its turn. The
   periodicity probe made this a run result, and the infinite execution's
   `Fair` was argued from the period. A progress statement that takes `Fair`
   as its premise would therefore not state WAIT-2's promise. #1180 has
   since proved it for the variant whose rounds are atomic statements alone,
   and kept `Fair` as weak fairness beside the rest of the promise
   ([the end of this record](#review-after-the-first-evidence)).
2. **EXEC-7 admits orders no execution follows.** In the barred rows every
   strand the order names exists and has begun its statement. A false guard
   is what bars the order: the parent's statement has begun and has no
   guard, WAIT-2 promises it takes effect, and the input forbids it. This
   adds to the earlier witness of section 3 of
   [`Fixtures/Determinism.lean`](../../../proof/Fixtures/Determinism.lean),
   where the order names a strand that does not exist. A reading that admits
   only followable orders as inputs removes the conflict. So does a reading
   in which WAIT-2's promise is conditional on the order.
3. **What reaching a legal wait means.** The witness is the contention script
   whose rounds are atomic statements alone. If a statement that begins and
   at once takes effect counts as reaching a legal wait, WAIT-2's premise
   holds and B must take effect. If it does not, A reaches no wait and WAIT-2
   promises nothing. The draft's wording does not decide which reading
   holds.

## Review after the first evidence

- **Were the two schedules shown?** Yes, both, from the script of the
  source program, with the cell's successive values and the final status.
  No step was missing: the machine had every construct the scripts needed.
- **What did the controls and the progress condition give?**
  - The early join stops in legal waits under every interleaving and every
    order.
  - The late join reads 1 as well as 2.
  - The full queue stops as EXEC-8 admits, and the control with room for 9
    items completes.
  - The orders tell a barred input from a deadlock.
  - For progress, the interpreter's `Fair` admits starvation that WAIT-2
    excludes (finding 1).
- **What is each result?** Each result is classed in the table above. Still
  open:
  - safety, completion and progress of the source program for every
    execution derived from its source rather than from a transcribed script;
  - `InputsDetermineContexts`.

  The readings of findings 2 and 3 are settled since: the draft's EXEC-7 now
  admits as inputs only orders that an execution follows, and its WAIT-2
  counts each wait a strand begins, also one that ends at once, as reaching
  a legal wait ([the independent prediction](PREDICTION.md#the-drafts-added-sentences-and-their-examples)).
  Safety, completion and progress of the source program are settled since,
  from one walk of every interleaving of the program derived from its
  source, under every environment: no execution has a stuck strand or a
  race (`firstCaseSafe`, #1201), and every fair execution ends with status 0
  after the shared state held 1 and then 2 (`firstCaseProgress`, commit
  `b21bbbb21`, `proof` check of fast workflow run 49507579401;
  [the first case's record](FIRST-CASE.md#evidence-on-2026-12-15)).

  Finding 1 is settled since by #1180. `Fair` stays as weak fairness, and
  the model states the rest of WAIT-2's promise for a begun statement as
  `StarvationFree`, conditional on WAIT-2's premises
  (`BoundedComputing` at a driver count, and `BlocksEnd`), all in
  `Interpreter.lean`. On the contention script whose rounds are atomic
  statements alone,
  [`Fixtures/Starvation.lean`](../../../proof/Fixtures/Starvation.lean)
  proves for every turn, by Lean's kernel and induction on the rounds,
  that the execution in which B begins and the root then takes every
  turn is `Fair`, that it meets those premises at one driver, and that
  it is not `StarvationFree` (`contention_fair_not_starvationFree`);
  and that the execution in which B takes its turns until it completes
  is all three (`contention_served_fair_starvationFree`; commit
  `362ef8710`, `proof` check of fast workflow run 49538933791, and
  again after main's merge, commit `9f2fe6703`, run 49540426739). That
  proof replaces the periodicity probe of that variant; the probe of
  the variant with a waiting host call stays.

## Which starts can complete under the implicit joins

The following comparisons derive dependencies from WAIT-2 and WAIT-3
in the [draft](../../../spec/next/kernel-spec.md). Hold the initial data
and external events fixed. A completion path here is a finite sequence of
enabled steps that lets the participants finish and their starter pass its
joins. Assume no exhaustion or external end. A report cannot complete a
join, and classifying a wait as legal or a schedule as fair supplies no
enabling step.

### The only enabling write

In [the first case](../../../tests/programs/bound_context_block_end.wf),
the child can reach its guard at zero. The parent's atomic statement
neither names the binding nor leaves the block. The parent can write 1,
the child can write 2 and return, and the parent can finish the loop-body
join and exit with 0. A local proof mentioning the binding before the
write would fail there. A proof at the body's end can read it after that
join. Neither changes the order. The source bytes and the derivation of
the start and join in [FirstCase](../../../proof/Whitefoot/FirstCase.lean)
stay the same.

With a statement reading the binding before the write, the parent waits
for the child before it can change zero. Only the parent can enable the
child. No order of steps can finish both, even from the initial state.
[FirstCaseProgress](../../../proof/Fixtures/FirstCaseProgress.lean) checks
the early read from source, including the absence of the parent's effect.

### Room for the ninth item

[The queue](../../../tests/programs/deadlock_loop_join.wf) starts one
bound producer in a loop. The consumer starts after the loop, so the
loop-body join requires the producer to finish all nine puts first.

| Capacity and placement | Steps available |
| --- | --- |
| 8, bound producer | Eight puts fill the queue. The ninth needs a take, the first take needs the join and the join needs the ninth put. No completion path exists. |
| 9, bound producer | Nine puts fit. The producer returns, the join completes, the consumer starts and takes nine items. The entry activation can complete its exit join and return 0. |
| 8, unbound producer alone in a helper that must return before the consumer starts | The helper's implicit exit join replaces the loop-body join in the same cycle. |
| 8, both starts unbound in one activation before it returns | After eight puts the consumer can take one item. The ninth put and eight remaining takes can finish, then both exit joins can complete. |

The first two rows also have the interpreter controls above. The helper
variants follow by moving the required exit join. In either blocked
example an independent periodic timer can keep taking steps or waiting
on the host. It cannot change the cell, remove an item or start the
consumer. The same blocked subset remains even when the whole execution
does not meet the report condition.

### Losing a possible completion

Start two takers with one token. Each atomically waits for and removes
one token. Only R returns a token in a second atomic step before finishing.
The other taker D finishes without returning one. With both children
started, the order R takes, R puts, D takes permits both to finish. If D
takes first, R cannot take and its put is unreachable. This prefix loses
a completion that existed initially. These schedules have different
shared-effect orders under EXEC-7, even with identical external events.

The proposal B in [PROGRESS](PROGRESS.md) would exclude a closed local
wait in both situations. It does not distinguish an initially impossible
completion from a choice that destroys an opportunity. The design decision
`concurrency-is-no-worse-than-one-driver` compares many drivers with one.
Draft EXEC-8 classifies stops and allows a report when all unfinished
strands wait on false guards or on other strands with no host operation
outstanding. It gives neither that comparison nor a completion guarantee
for a subset. Both token orders are possible on one driver. What progress
to require remains open.

### One result per iteration and a batch at return

In [the worker program](../../../tests/programs/context_starts_concurrent.wf)
each bound tick joins before the addition that uses it. The helper starts
sixteen unbound workers, then waits at activation exit. Each worker can
increment the ready count before waiting for 16. Joining each worker in
the starting loop would prevent the second start. With the exit joins,
all sixteen can finish, each adding the sum of 0 through 9,999, for a
total of 799,920,000 and a completion count of 16.
