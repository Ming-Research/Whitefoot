# An independent prediction for the first concurrent program

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Schedules](SCHEDULES.md)

This record states what the draft specification alone says
[the block-end case](../../../tests/programs/bound_context_block_end.wf)
does, so that the Lean statements of #1172 and #1175 and the interpreter
probes of [the schedules record](SCHEDULES.md) can be compared with a text
written apart from them. It also lists where the draft, the Lean model and
the evidence disagreed, and what became of each disagreement.

The prediction was derived in #1174 from `spec/next/kernel-spec.md` and
`spec/next/kernel-appendix.md` at main `5e92af0d497788ee1fd969f7f9600074655a0fdc`,
before the sentences of #1179 were added. Each claim carries one label:

- **source reading**: read from the specification or the source, not run;
- **CI run**: a result of the project's CI that the engine's records hold;
- **Lean proved** or **Lean open**: the statement's state in
  [`theorems.txt`](../../../proof/Whitefoot/theorems.txt) at this record's
  commit.

## The prediction

All of this section is source reading.

### Verdict: accepted

| Fact relied on | Draft rules |
| --- | --- |
| Both functions are written `pure waits`; `main` takes no parameter and may wait. | GRAM-2, WAIT-1, PROG-3, FN-7 |
| `wait_until_set`'s one parameter `cell: Shared<u64>` is a value parameter. `Shared<T>` is `opaque nocopy` with a release, so the argument is written `move handle`. | GRAM-3, TYPE-12's `Shared<T>` row, OWN-16, appendix A |
| `spawn wait_until_set(...)` is the whole right-hand side of a `let`, its callee waits, and every parameter is a value parameter. Each `atomic` statement is a waiting step in a waiting function. | WAIT-3, WAIT-1, SHARE-2 |
| Each `atomic` statement names one handle (`&cell`). Its guard only reads and reaches no self-changing path. Guard and block together name the binding, and the block holds no waiting call and no nested `atomic`. | SHARE-2 |
| After `pending` comes one `atomic` statement, which does not name `pending` and has no edge leaving the loop body, so the join is at the body's end. | WAIT-3 |
| Both effect rows are `pure`: neither function has a reference parameter, and a shared object's state is in no row. | EFF-1, EFF-2, SHARE-1 |
| No overlap is permitted: the loop body waits, and `return` has a leaving edge. | PAR-1, PAR-2 |
| No partial operation needs a fact: there is no arithmetic, subscript or contract. | OP-17, REL-6 |

One point was not checked byte for byte. FORM-2 requires the source to equal
the draft's canonical rendering, and no renderer of the draft exists yet; the
active compiler's acceptance of the file stands in for it.

### Steps and the schedules that can occur

R is the root context and S the started strand. The steps follow GRAM-13's
rows.

| Step | What it does |
| --- | --- |
| r1 | `shared_new` creates the object O, state 0; `cell` holds handle h1. |
| r2 | The loop takes its endpoints; the binder is 0; the body is entered. |
| r3 | `shared_share` gives h2. |
| r4 | `spawn`: h2 moves into the call, S starts, R goes on. |
| r5, r6, r7 | R's `atomic` begins (the statement counts as a handle), takes effect (state 0 to 1), completes. |
| r8 | The join of S at the body's end; `pending` holds `unit` from here. |
| r9 | The body's cleanup (`pending` has no release work, `handle` was moved); the binder is 1; the loop is left. |
| r10 | `exit_status(code: 0_u8)`, a host call that does not wait. |
| r11 | `return`: `cell` is released first. h1 is the last handle, so O's end of life follows and releases the state once. Then the return sink is reached and the execution ends. |
| s1 | S's activation begins with parameter `cell` = h2. |
| s2, s3 | S's `atomic` begins; while the state is 0 it waits legally. |
| s4, s5 | It takes effect: the guard is true (state 1), the state goes from 1 to 2, the statement completes. |
| s6 | `return unit` releases the parameter (h2 ends); S completes. |

Only three order constraints hold:

1. r4 comes before s1.
2. r6 comes before s4. The guard forces this, so the one total order of shared effects can only be "R, then S".
3. s6 comes before r8.

Every other interleaving can occur. Two of them must both be shown:

- S begins first and waits while the state is 0.
- R writes 1 first, and S's guard is true at its first evaluation.

The safety facts follow:

- **Handles and end of life.** At most four handles exist: h1, h2 and the two statements. All end before the execution ends. O's end of life happens exactly once, and the state is released, not received by a close (EXEC-2, EXEC-6, GRAM-13's `return` row, STOR-3).
- **No race.** R and S touch disjoint bindings: S touches only its moved parameter, and R does not touch `pending` before the join. The state is reached only inside `atomic` statements, which the total order of shared effects orders (EXEC-4, SHARE-3).
- **No stuck strand.** Every step is defined. S's wait at s3 and R's wait at r8 are legal waits (EXEC-5, EXEC-8, WAIT-2).

### Facts at each actual arrival

- **Loop header.** It is reached twice (b = 0, b = 1) with `0 <= b` and `b <= 1`. The edge into the body adds `b < 1`, and the edge out of the loop adds `b >= 1` (STATE-5).
- **R's block.** After its `set`, `value^ == 1`. It is reached once.
- **S's block.** At its entry `value^ != 0`, the guard; after the `set`, `value^ == 2`. It is reached once, at the effect point, where the state is 1. An evaluation of the guard that reads false is no arrival.
  - The guard fact at the entry rests on STATE-2's atomic statement row. That row is one of #1179's additions (divergence 2 below).
- **Every read value** lies in its type's range.
- **Facts that must not hold:**
  - facts about object identity, handle counts or the other strand;
  - facts about the state after an `atomic` statement ends;
  - facts about `pending` or the callee between the `spawn` and the join.
- **SAFE-2 here.** No obligation of this file uses any of these facts, so SAFE-2 says here only that the recorded facts are true, not that the facts used are (divergence 8).

### Completion and the exit

Under three conditions the execution completes:

- resources are not exhausted (SCOPE-3);
- the host does not terminate the execution (HOST-2);
- WAIT-2's progress premise holds.

Under them:

1. R's unguarded statement eventually takes effect.
2. From then on the state is not 0 until S writes it, so S's statement eventually takes effect.
3. Once S completes, R's join eventually takes its next step.

The external history is then the one host call `exit_status` followed by the end event of the entry's return. The status reports code 0, and the state is 0, then 1, then 2 before it is released.

**Counter-example.** Move only the join before R's `atomic` statement. R then waits for S, and S waits for its guard. Both are legal waits and the execution does not complete (EXEC-8, third paragraph). Safety still holds; progress does not.

## Evidence compared

| Evidence | Agrees? | Label |
| --- | --- | --- |
| `programs::contexts::an_unused_bound_spawn_joins_after_the_statement_that_enables_its_guard` requires exit 0 at one and at four drivers. | Yes. | CI run, active specification's compiler: 255 runs, 255 passed. |
| `lowering::tests::contexts::an_unused_bound_context_awaits_after_the_atomic_statement_at_block_end` puts the await after the `atomic` statement, at the body's end. | Yes. | CI run: 250 runs, 250 passed. |
| The draft's machine, `proof/Whitefoot/Interpreter.lean`. `atomicStep` waits on a false guard, taking no step; `stepStrand` completes a join; `pendingStep` makes the strand that ended the last handle take the end of life before its next row. | The same steps. One restriction is the model's own: a later statement on the object takes effect only after the earlier one completes (r7 before s4). It changes no observable behaviour. | Source reading |
| The construct rows of `proof/Whitefoot/Rows.lean`, lines 707 and 1063. | `spawn` and `atomic_stmt` are still outside the model, so the file's start, join and atomic instructions are transcribed by hand (as [the schedules record](SCHEDULES.md) does). | Source reading |
| `theorems.txt`. | `StopsPartition`, `HappensBeforeStrict`, `EndedTakesNoStep` and `AllocationTotal` are proved. `GuardHoldsAtEffect`, `AtomicExclusive`, `StartedStrandIsolated`, `ChapterTwelveRaceFree`, `EndOfLifeOnce`, `InputsDetermineContexts`, `JoinKeepsCovered` and `JoinBoundsHold` are open. | Lean proved / Lean open |
| The counter-examples of #1033, #1130 and #1131. | All three are faults of shared Lean statements: an overlapped member with a `Frozen` object; comparing a closed object through a reference never read; a count that is right while the starter keeps a handle to a closed object. This program has no overlap site and no `Frozen`, so none reaches it. | Source reading |
| The "actual arrival" counter-example candidates of #510, #893, #899 and #900 at a STATE-4 join. | This program has no such join (no branch, and the loop has one exit), so they need their own example, such as the `x < y` example of [the proof plan](PROOF.md). | The example does not cover them. |
| The expectations of [the proof plan](PROOF.md) and [the schedules record](SCHEDULES.md). | Yes: the parent writes 1, the child writes 2, the join completes, under both schedules. | Source reading; the schedules record's probes are CI runs of the proof check. |

**How the counts were read.** Both counts were read on 2026-12-15 from the engine's records: `timed_tests` joined to `timed`, for the two tests by their `test_names` rows (9984 and 11018). The bound is every run the store held, readings up to 15281. The latest run counted for each test is reading 15233, a `gate.yml` run on main `71868a2bf2865f41f592c16ee0625de5bee350cc`.

## Divergences found

1. **A started call hands its postcondition to the starter before the join.**
   - Draft text: CALL-6 and STATE-2's call row make a call's postconditions facts at its normal continuation. For a starting call, WAIT-3 lets the starter go on to the next statement, and no sentence defers the facts to the join. The active specification is silent in the same way.
   - Example: the callee `ensures x >= 5_u64` never returns when `x < 5`, and the starter computes `10_u64 / a` right after the `spawn`. Read literally this is accepted, and with `a = 0` the division by zero executes.
   - This program's callee has no contract, so it is not affected.
   - Source reading. The owner chose to have the facts hold only after the join (#1174, question `spawn_facts`, option 1).
   - Destination: #1178.
2. **The draft lacked the guard as a fact at the block's entry.**
   - STATE-2 admits facts only from its table, and the table had no row for an atomic statement; the active specification has one.
   - Example: `atomic value = &cell when value^ != 0_u64 { set value^ = 2_u64 / value^; }` is accepted only with that row.
   - Destination: this work, through STATE-2's atomic statement row.
3. **The draft did not say what an atomic statement's binding knows of the state at entry.**
   - Example: two statements on one handle, the first sets `value^ = 1_u64` and the second computes `10_u64 / value^`. Another strand may write 0 between them, so the second must be refused.
   - Destination: this work, through STATE-3's new bullet.
4. **EXEC-7 did not limit which shared-effect orders are inputs.**
   - The Lean interpreter (`inTurn`, `stepBy`) follows a given order as an instruction. Given `[S, R]`, R's effect is held back, S's guard stays false, and the machine stops in a deadlock the program does not have ([the schedules record](SCHEDULES.md), finding 2).
   - `SafeRuns` uses `Env.unordered`, so the safety statements were unaffected.
   - Destination: this work, through EXEC-7's new sentence and its mark on `Env.unordered`.
5. **The Lean `Fair` is weaker than WAIT-2's promise.** With two contexts taking turns on one object, a third begun statement may wait for ever under `Fair`, while WAIT-2 promises it takes effect ([the schedules record](SCHEDULES.md), finding 1). `Fair` is enough for this program (Lean proved: `firstCaseProgress` in [FirstCaseProgress.lean](../../../proof/Whitefoot/FirstCaseProgress.lean), from the kernel's walk of every interleaving; commit `b21bbbb21`, `proof` check of fast workflow run 49507579401). Destination: #1180, which kept `Fair` as weak fairness and stated the rest of the promise apart as `StarvationFree` ([the schedules record](SCHEDULES.md#review-after-the-first-evidence)).
6. **The entry's final `return` checks no leftover value in the Lean machine.** `applyControl`'s `ret` case ends the execution without the release-work check other returns make. The top statement must assert that the four handles have ended and O's end of life has happened before the execution ends. Otherwise a translation that drops `cell`'s release would pass. Destination: #1172.
7. **Unclear references in the draft.** None changes this program's result.
   - EXEC-2 did not say which strand takes an end of life.
   - WAIT-3 did not order a block-end join against that block's other releases.
   - EXEC-8's "return of its entry" did not say it comes after that return's releases.
   - Appendix B's `exit_now` doc cites WAIT-2 for the end of the execution, whose rule in the draft is EXEC-8.
   - The status's report of `code` was stated only in `exit_status`'s doc string.
   - Destination: this work for all but the `exit_now` doc (see the last section).
8. **The example cannot test the cover check.** No obligation here uses a fact, so the planned control "drop an arrival of a fact that an obligation uses, and the cover check must fail" cannot be run on it. The variant of divergence 2, `2_u64 / value^` in S's block with a final state still 2, serves as that control. Destination: #1172.

## The draft's added sentences and their examples

Each sentence below is in `spec/next/kernel-spec.md` or
`spec/next/kernel-appendix.md`. The owner confirmed all of them through the
overseer on 12-15 as clarifications that change no behaviour.

- **STATE-2, a row for an atomic statement.**
  - What it adds: at the block's entry, the guard's relation holds as a branch states it on its true edge, and so does each invariant the state's type carries.
  - Example: divergence 2. The probe in [`Fixtures/States.lean`](../../../proof/Fixtures/States.lean), section "The entry of an atomic statement's block", derives `0 < value^` once a guard states it, and checks a carried `Pair` invariant at the entry.
- **STATE-3, the state is a root of its own at each arrival.**
  - What it adds: the root is known along no path, as a reference parameter's referent is at entry (STATE-6). A fact from before the statement stays a fact about the values it names and none about this version.
  - Example: the contrast the owner asked for.

    ```
    let saved = 0_u64;
    atomic value = &cell when value^ != 0_u64 {
      set saved = value^;
    }
    atomic value = &cell {
      let a = 10_u64 / saved;   // admitted: saved is unchanged and its value carries the guard's fact
      let b = 10_u64 / value^;  // refused: this arrival's state is known along no path
    }
    ```

    The probe models this: the arrival that holds 0 at the second statement is covered, and the reading that keeps the first statement's version is not. A state that carries `value^ == 1` to the new version fails by that fact. The derivation finds `0 < saved` and not `0 < value^`.
  - One-word cells need no sentence: SHARE-3 already makes each of their reads a point and a value of its own.
- **EXEC-7, orders are read from the execution.**
  - What it adds: a list that no execution follows is the order of no execution, and no strand waits for its place in one.
  - Example: `[S, R]` on this program is no execution and no deadlock.
  - Prescribed orders keep one use, comparing two executions in `InputsDetermineContexts`.
- **WAIT-2, beginning a wait reaches a legal wait.**
  - What it adds: beginning a waiting host call, an atomic statement or a join is reaching a legal wait, also where the wait ends at once. A host call that does not wait is none.
  - Example: [`poll_contexts.wf`](../../../tests/programs/poll_contexts.wf) polls an object with statements that take effect at once. The progress premise holds for it, and its producer must run. The CI test `a_context_polling_an_object_lets_the_producer_run_on_one_driver` checks this.
  - A loop of waiting host reads whose data is already there is the same case. A loop of host calls that do not wait reaches no wait, and WAIT-2 promises nothing around it.
  - The runtime matches: `wf_context_pass` in `compiler/src/backend/completion/bridge.c` counts every wait answered without suspending and yields after 64 when another context is ready.
  - WAIT-2's progress line and the Lean `Fair` are unchanged here. #1180 later kept `Fair` as weak fairness and added `StarvationFree` beside it for the rest of that line's promise.
- **EXEC-2, who takes an end of life.**
  - What it adds: the strand that ended the last handle takes it, before its next step of a construct table row.
  - Example: one release that ends the last handles of two objects leaves both ends of life to that strand, before its next row (`pendingStep`).
- **WAIT-3, the block-end join comes first.** A block-end join comes before the releases of that block's scope exit. The lowering does the same (`await_point` in `compiler/src/lowering/rewrite/expand/contexts.rs`: "at the block's end, ahead of the releases its block owes").
  - Example: a bound start whose result has release work, joined at the block's end because no later statement names it.

    ```
    fn hand_back(cell: Shared<u64>) -> result: Shared<u64> pure waits {
      return move cell;
    }

    for @once (index in 0_u64..1_u64) {
      let handle = shared_share::<u64>(shared: &cell);
      let pending = spawn hand_back(cell: move handle);
      atomic value = &cell {
        set value^ = 1_u64;
      }
    }
    ```

    With the join first, `pending` holds the returned handle from the join on, and the scope exit's release of `pending` ends that handle. With the release first, `pending` would hold no value when it is released, a release EXEC-5 does not define, and the handle the join then delivers would have no owner left to end it.
- **EXEC-8, when the entry's return ends the execution.** It ends the execution when it reaches the return sink, after the joins and releases it owes. In this program `cell`'s release, and O's end of life, come before the end. `exit_now` still ends the execution at its context end event.
- **Appendix B, the exit code.** A status `exit_status(code)` returns reports `code` as the process's exit code, whether the entry returns it or `exit_now` ends the execution with it.
  - Example: an entry that ends with `return exit_status(code: 3_u8);` exits with code 3. A started context that holds `exit: ProcessExit` and calls `exit_now(exit: &exit, status: exit_status(code: 3_u8))` before the entry returns also makes the process exit with code 3. Before the sentence, only `exit_status`'s doc string said what code a status reports, and nothing in the draft's prose tied either way of ending to that code.

## What has no new sentence

- **When storage is physically returned.** An end of life is the object's logical end. Addresses are not observable (EXEC-1, STOR-8), so when the runtime gives the memory back is no part of it.
- **Releasing earlier than the text orders.** The draft's observable behaviour is the external history and the way the execution ends (EXEC-7). An implementation may release earlier only where that is unchanged, which follows from that definition.
- **The `exit_now` doc's reference.** Appendix B's `std::process` record must equal `lib/std/process/module.wfm` byte for byte (`.github/check-spec-next.py`), and that file equals the active specification's record, where WAIT-2 is the right rule. The reference changes when the draft becomes the active specification, record, library and specification together. The appendix's prose already names EXEC-8.
