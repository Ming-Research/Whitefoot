# The first concurrent case in Lean

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Schedules](SCHEDULES.md) · [Prediction](PREDICTION.md)

This record belongs to item #1172. It states, in Lean, what the first
concurrent program, [bound_context_block_end.wf](../../../tests/programs/bound_context_block_end.wf),
should satisfy, and lists the premises the statement still rests on. The
statement is [FirstCase.lean](../../../proof/Whitefoot/FirstCase.lean). The
kernel's checks are in [FirstCaseProbe.lean](../../../proof/Whitefoot/FirstCaseProbe.lean)
and the native runs in [Fixtures/FirstCase.lean](../../../proof/Fixtures/FirstCase.lean),
with the same derivation run on other source forms in
[Fixtures/FirstCaseCorners.lean](../../../proof/Fixtures/FirstCaseCorners.lean).
The two schedules, their kernel checks and the proof of `FirstCaseReachable`
are in [FirstCaseSchedules.lean](../../../proof/Whitefoot/FirstCaseSchedules.lean)
(item #1193). Item #1175 proves the other propositions. The draft is `spec/next/` at main
`5e92af0d4`.

## One program, one reading

The file's bytes are a literal, `firstCaseBytes`. `lake exe runs` compares
them with the file on every proof check. The derivation tree is a literal
too, `firstCaseTree`, and the runner and a fixture compare it with the tree
the model's judgment derives. Both the views the judgments read and the
rows the machine runs read `firstCaseSource`, which is `readSource` of that
tree. As the owner chose, the reading is the one the construct rows already
used, not part L13's record view. Item #762 moves both to the record view
once that view has `spawn` and atomic statements.

Execution uses one code, `firstCaseCode`. Its rows look up each statement
position through `posInfo`, which the kernel can reduce. The runner's own
code uses a hash-map memo instead, and a fixture checks that the two codes
give rows of the same shape at every point of the file. There is one start
state (`Machine.start`), one step relation (`stepBy`, through `Reaches` and
`Fair`) and one set of events (`EvKind`).

The rows derive the starting call, its join and the atomic statements from
the source. No join in `firstCaseCode` is written by hand.

- `let x = spawn f(…)` starts a context whose result goes to `x`. A `spawn`
  that stands as a whole statement starts one with no result.
- The join of a bound call stands where WAIT-3 puts it: at the start of the
  first later statement of its block that names the binding or has an edge
  leaving the block, else at the block's end. A return, a propagation, a
  `break` or `continue` of an enclosing loop and a delivery out of the block
  all count as leaving edges, resolved as the rows resolve them. The joins
  of one site are made in the order of their starts.
- A function that starts a call as a whole statement joins every context it
  started before each return.
- An atomic statement reads its handle, binds the reference and begins. Its
  guard is the statement's test. The end of its block completes it.

In this file the join of `pending` comes after the root context's atomic
statement and before the counted loop's update. The compiler's lowering
test `an_unused_bound_context_awaits_after_the_atomic_statement_at_block_end`
expects the same place.

## The propositions

Each is a closed `Prop` with a row of part L14 in
[theorems.txt](../../../proof/Whitefoot/theorems.txt). `FirstCaseReachable`'s
row is `proved`, and the others are `open`.

| Proposition | What it says |
| --- | --- |
| `FirstCaseParses` | The bytes derive `firstCaseTree` [GRAM-1, GRAM-2]. |
| `FirstCaseAccepted` | The bytes parse, GIVE-1 finds no failure, and WAIT-3, SHARE-2 and SHARE-1 reject nothing in the views read from the tree. |
| `FirstCaseReachable` | Two schedules are reachable with every order open, and no execution passes both. In the first, the child's step that begins its atomic statement leaves the state at 0 with the root's statement not yet in effect, and the child's next step waits there. In the second, the root's statement has taken effect before that step, and the state is 1 before it and after it. In every order of the inputs no machine comes after a step of each kind. The proof of that last part rests on `StepsAppendToTheTrace` (part L1): each step of an execution only appends to the trace. |
| `FirstCaseSafe` | `SafeRuns` holds for every `env`: no reachable machine under `env.unordered` has a stuck strand or a race. |
| `FirstCaseProgress` | Every `Fair` execution under `env.unordered` passes a machine whose shared state holds 1, then one where it holds 2, and ends with status 0. Its trace holds, in this order, the start, the root's atomic effect, the child's atomic effect, the end of one of the child's handles, the join, the object's end of life and the end. An atomic effect's event carries no value, so the values come from the stores. |

`FirstCaseFactsWith` takes the symbolic code part L8 derives, its history
reading and its join points as parameters. It says that every arrival
`arrivalsOf` reads from an execution is covered [STATE-1]. Once L8 derives
the symbolic code of a `Source` (#762), it becomes the closed
`FirstCaseFacts`, the sixth proposition.

`arrivalsOf` is defined from the machines alone. An arrival is a step that
brings a strand's running frame to a point with no release left to run on
the way. It reads the store there and the store at the activation's first
arrival. The history comes from `hist`, and each root is the activation's
binding. Each join records the predecessor it was reached from. The runner's
state monitor takes from `stepArrivals`, the per-step function that
`arrivalsOf` is built on, which steps are arrivals. It records each
activation's entry store and the point an arrival came from as it runs,
because recomputing them over the whole prefix at each of its ten million
arrivals would be quadratic. A fixture checks that `arrivalsOf` gives the
same entry store, the same edge at the counted loop's header and the
activation's binding for each root, against values read by hand from the
first case's machines.

## Premises

### What the first case settles

| Premise | How it is settled | Class |
| --- | --- | --- |
| Bytes and tree are the file's | `lake exe runs`, the fixture guards | run |
| Judgment and execution read one program | by definition: both read `firstCaseSource` | definition |
| Starts, joins and atomic statements come from the source | the rows above; fixture guards | run |
| The row at the starting call starts a context for `pending` | `firstCase_start_row` | proved |
| The machine starts the context within five steps | `firstCase_starts` | proved |
| Chapter 12's views pass the file and refuse [wait3-neg-callee-does-not-wait](../../../tests/conformance/cases/wait3-neg-callee-does-not-wait.wf) with WAIT-3 | `firstCase_views_pass`, `refusedCase_views_reject` | proved |
| An activation joins its contexts before it leaves (item #494's `ChildrenJoinedBeforeLeave` on its unmerged branch) | implied for this code by `FirstCaseSafe`, which has no stuck step at all | source reading |

The kernel proved each of these theorems by `decide +kernel`, with Lean's
standard axioms only, within the default heartbeat limit.

### Values that stand in for later parts

Each is a field of `firstCaseParams` or `firstCaseTyping`. Once its part
exists, the value that part gives must be shown equal to this one at the
points listed.

| Value | Stand-in | Rule | Owner | Points used |
| --- | --- | --- | --- | --- |
| `operation` | part L5's `tableOperation` with the canonical NaN rule, plus the row of `std::process::exit_status` | OP-17, HOST-1 | L5; the host row with the appendices' declarations | guard `!=` at `wait_until_set [0]`; `main [2]` |
| `callee` | functions of the source by name; `shared_new` creates a shared object; `shared_share` makes a further handle; `exit_status` is an operation | EXEC-2 | L13 (#762), the prelude (#766) | `main [0]`, `[1,0,0]`, `[1,0,1]`, `[2]` |
| `release` | the return of `wait_until_set` releases `cell`, and the return of `main` releases `cell`, each with the handle walk | STOR-3 | L4 `releaseParam` over #762's body | `wait_until_set [1]`, `main [2]` |
| `readOnlyTarget` | both handles are `Shared`, not read-only | SHARE-1, SHARE-2 | L3 | `main [1,0,2]`, `wait_until_set [0]` |
| `step`, `outcome` | refuse | — | L4, L6 | none |
| `firstCaseTyping` | the types `u64` and `Shared<u64>` with their property cells and owned parts; a `Shared` handle at both statements; a guard that reaches `u64`; a result with the drop property | TYPE-12, OWN-15 | L3, L4 (#762) | the views of both atomic statements and the starting call |

### Judgments the model does not yet run on a source

| Judgment | Rules | Owner |
| --- | --- | --- |
| Typing of the source | chapter 6 | L3 (#762) |
| The form judgments that need a context | GRAM-6, GRAM-8, GRAM-12, GRAM-14, GIVE-2 | L3, L13 |
| Ownership with `spawn` and atomic events | chapter 9 | L4. Its event view `Ev` has neither, and `reached_shape` holds of one strand only. |
| Calls and effects | WAIT-1, EFF-5 | L6 (#494, unmerged) |
| Facts at each point | chapter 11 | L8 (#762) |

The rows also leave one construct unmodeled. A `break`, `continue`,
delivery, return or propagation inside an atomic block leaves the block,
and the statement must complete on that edge [SHARE-2, SHARE-3, GIVE-1]. The
rows end such an edge outside the model, with its reason, and a fixture
checks this for a break, a delivery and a return. The first case's blocks
end only at their ends, so its statement does not need this.

No fixture runs a propagated failure. The stand-in refuses the `outcome`
parameter that part L6 gives [ERR-3], so the join before a propagation that
leaves a starting call's block, the joins before a propagated return, and a
propagation out of an atomic block are read from the rows' code alone. They
take the same `leavesBlock` and `returnWith` as a return does.

### Shared definitions the propositions take as given

- **`Fair` is weaker than WAIT-2.** Finding 1 of [SCHEDULES.md](SCHEDULES.md#findings)
  has a schedule in which a begun statement with no guard never takes
  effect, while `Fair` holds at every point. Item #1174 found the same. `FirstCaseProgress` takes `Fair`
  as its premise. For this file a weaker premise only makes the claim
  stronger, and the file has no repeated contention: the root's statement
  is the only one that can take effect while the child's guard is false.
  So the claim is still expected to hold (source reading). That at least
  one execution of the file is `Fair` is proved (`firstCase_fair_exists`),
  so the statement cannot hold for want of a fair execution. Correcting
  `Fair` to WAIT-2's promise is item #1180's, as
  [PREDICTION.md](PREDICTION.md#divergences-found) records.
- **EXEC-7 admitted orders no execution follows** (finding 2 of
  [SCHEDULES.md](SCHEDULES.md#findings)). The draft now reads each order
  from the execution, and `Env.unordered` carries that sentence. Both
  statements over all executions read `env.unordered`, and the reachability
  witnesses use the empty environment. So no prescribed order enters the
  first case.
- **What reaching a legal wait means** (finding 3) is now stated by WAIT-2:
  a strand reaches one at each wait it begins, also one that ends at once.
  The file does not exercise it: no statement of the file contends with
  another for its object.
- **The entry's last return does not check for values left to release.**
  `FirstCaseProgress` requires the object's end of life before the end. The
  machine makes the end of life only when the object's last handle ends.
- **No obligation of this file uses a fact.** Leaving out an arrival that a
  used fact needs cannot fail here. Item #1174 proposes a variant with
  `2_u64 / value^` in the child's block for `FirstCaseFacts`.

## The three predictions compared

Item #1173 ran hand-written scripts of the file on the interpreter
([SCHEDULES.md](SCHEDULES.md)). Item #1174 derived its behavior from the
draft alone ([PREDICTION.md](PREDICTION.md)). This work derives the rows
from the source.

| Claim | This work | #1173 | #1174 |
| --- | --- | --- | --- |
| Verdict | the modeled judgments accept it (run; chapter 12 proved) | — | accepted (source reading) |
| Join | derived after the root's atomic statement, before the loop's update | placed there by hand | at the loop body's end, WAIT-3 sentence 5 |
| Events and values | start; root sets 1; child sets 2 (read from the stores); child's handle ends; join; object's end of life; end | values 0, 1, 2; status 0 | start before the child; root's effect before the child's; child done before the join |
| Schedules | both occur in the interpreter's execution | both | both reachable |
| Join moved before the root's write | stops, root at the join and child at its guard | legal waits in every interleaving | legal waits, EXEC-8 |
| Status | 0 | 0 | 0 |

The three agree on every claim. Item #1174 also notes that the model
completes the root's statement before the child's takes effect. The trace
above shows that order too.

Two findings of #1174 bear on the language, not on this file:

- A `spawn`ed call's postcondition reaches its starter before the join. The
  owner chose that it holds only after the join, in #1174's question
  `spawn_facts`.
- The draft did not list the guard as a fact at the block's entry, nor say
  what a statement's binding knows of the state at entry. It now does, by
  STATE-2's row for an atomic statement and a bullet of STATE-3
  ([PREDICTION.md](PREDICTION.md#the-drafts-added-sentences-and-their-examples)).

## Evidence on 2026-12-15

This review was written 1 h 42 min after the three items started, at
04:01 UTC. It comes before the planned four hours because #1174's
`spawn_facts` finding is a counterexample to the language's safety.

| Result | Class |
| --- | --- |
| The file's bytes and tree equal the literals | run |
| `FirstCaseParses` | open: #1175, by the worked example's route (`RecognitionExact`, `GrammarUnambiguous`, literal lemmas) |
| Chapter 12's views pass the file and refuse the WAIT-3 case | proved |
| GIVE-1 finds no failure | run |
| `FirstCaseAccepted` | open (its chapter 12 conjunct is proved) |
| The row at the starting call; the start within five steps | proved |
| Join site, its edge and its scope exit | run |
| Status 0 and the event order | run, one execution |
| Both schedules | proved on 2026-12-15, 07:00 UTC (`firstCaseReachable`, commit `af6ccd152`, `proof` check of fast workflow run 49484971288); each schedule fails the other's check, also proved. The review's "run, in that execution" was one execution that met both of the statement's earlier, weaker conditions |
| The early join stops with both contexts waiting | run |
| Joins elsewhere: two starts joined at the statement naming both; a start in a value initializer's arm joined before its delivery; [wait3-pos-join-before-the-using-statement](../../../tests/conformance/cases/wait3-pos-join-before-the-using-statement.wf) exiting with 6 | run |
| Other source forms: later statements whose edges stay in or leave the starting call's block; whole-statement starts of two conformance cases, exiting as their manifest entries say; atomic blocks left at their end or by `continue`; chapter 12's views on 16 cases against their verdicts, a starting call in a contract clause among them | run |
| The arrivals of the execution equal the points the rows give, read by hand | run |
| `arrivalsOf`'s entry store, the edge the loop's header took and each root's place equal values read by hand from the machines | run |
| The shared state holds 1 and later 2 before the end | run |
| `FirstCaseSafe` | open |
| `FirstCaseProgress` | open (#1196). Proved on commit `a47ae9ecc` (`proof` check of fast workflow run 49489162521): a fair execution whose paths of steps are bounded reaches a machine at which no strand steps, and the steps it took are such a path (`fair_ends_where_bounded`, `FairEnd.lean`); the premise is met: the execution that gives each turn to the first strand that can step is fair (`firstCase_fair_exists`, `FirstCaseProgress.lean`). The walk of every interleaving that joins them waits for #1194 |
| The early join derived from the source (`let early = pending;` before the root's atomic statement) stops with the root at the join and the child at its guard, and chapter 12's views pass it | run (`Fixtures/FirstCaseProgress.lean`) |
| `FirstCaseFactsWith` | open, waits for L8 |

The machine had every construct the file needs; no step was missing. The
fixture guards fail on commit `b58f5f423` of this item's branch, which
restores the rows from before the derivation.

## What other items use of this work

| Item | Uses | Dependency |
| --- | --- | --- |
| #1175 | the five propositions, `firstCaseCode`, `arrivalsOf` and these premises | yes |
| #766 | replaces the stand-ins for `shared_new` and `shared_share` | yes |
| #762 | moves the views and rows to the record view, and closes `FirstCaseFacts` with L8 | inherits the views |
| #494 | its `ChildrenJoinedBeforeLeave`; whichever merges second reconciles `Rows.lean` | none |
| #824 to #834, #777 | nothing | none: their statements hold over any code, and this work adds no constructor of `Control`, `Mode` or `EvKind` |
