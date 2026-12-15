# Schedules of the first concurrent program on the interpreter

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Open obligations](PROGRESS.md)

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
