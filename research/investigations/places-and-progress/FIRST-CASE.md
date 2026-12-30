# The first concurrent case in Lean

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Schedules](SCHEDULES.md) · [Prediction](PREDICTION.md)

This record belongs to item #1172. It states, in Lean, what the first
concurrent program, [bound_context_block_end.wf](../../../tests/programs/bound_context_block_end.wf),
should satisfy, and lists the premises the statement still rests on. The
statement is [FirstCase.lean](../../../proof/Whitefoot/FirstCase.lean). The
kernel's checks are in [FirstCaseProbe.lean](../../../proof/Whitefoot/FirstCaseProbe.lean).
The proofs of `FirstCaseParses` and `FirstCaseAccepted`, and the kernel's
theorems of where the join is, are under [FirstCaseProof/](../../../proof/Whitefoot/FirstCaseProof/)
(item #1192). The two schedules, their kernel checks and the proof of
`FirstCaseReachable` are in [FirstCaseSchedules.lean](../../../proof/Whitefoot/FirstCaseSchedules.lean)
(item #1193). [Fixtures/FirstCase.lean](../../../proof/Fixtures/FirstCase.lean)
runs what no theorem states natively: one execution's event order and
values, the early join, the arrivals, the memo-backed rows and three more
programs. [Fixtures/FirstCaseCorners.lean](../../../proof/Fixtures/FirstCaseCorners.lean)
runs the same derivation on other source forms. Item #1175 proves
[`firstCaseWhole`](../../../proof/Whitefoot/FirstCaseWhole.lean) for the
case and its two division variants. Each program comes with a proof that
its bytes derive its tree. The examples there witness a fair execution,
a reachable end without host termination and a parent write while the
child waits.
The original reading used `spec/next/` at main `5e92af0d4`.

## One program, one reading

The file's bytes are a literal, `firstCaseBytes`. `lake exe runs` compares
them with the file on every proof check. The derivation tree is a literal
too, `firstCaseTree`. `firstCaseParses` proves that the bytes derive it, and
the runner compares it with the tree the model's judgment derives. Both the views the judgments read and the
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
- A bound call joins before the first later executable statement of its
  block whose executable subtree names the binding or has an edge leaving
  the block, or at block end [WAIT-3]. The rows ignore proof annotations
  at every depth when choosing the site. A return, a propagation, a
  `break` or `continue` of an enclosing loop and a delivery out of the block
  all count as leaving edges, resolved as the rows resolve them. The joins
  of one site are made in the order of their starts.
- A function that starts a call as a whole statement joins every context it
  started before each return.
- An atomic statement reads its handle, binds the reference and begins. Its
  guard is the statement's test. The end of its block completes it.
- An assignment over a value its target holds reads the old value into a
  temporary of the row, writes the new one and releases the old one on the
  edge, for a `u64` as for any other type [SET-1, WIN-4]. The counted loop's
  update of its binder is such an assignment.
- An edge that leaves scopes ends each binding, the last declared first, with
  the release of each one that is live, also where the release does no work
  [STOR-3]. Where a statement that tests a value takes such an edge, the row
  that tests only chooses the successor, and a row of its own takes the edge.
- A return with releases to make holds its results in bindings of its own,
  makes the releases, then takes the results back: by a read where the type
  has copy, by consuming otherwise [OWN-16].
- The bindings the rows make for themselves (a loop's endpoints, a held
  result, a discarded result) have names that start with `#`, as no source
  name and no name the realization keeps for the machine does.

In this file the join of `pending` comes after the root context's atomic
statement and before the counted loop's update. The compiler's lowering
test `an_unused_bound_context_awaits_after_the_atomic_statement_at_block_end`
expects the same place.

## The propositions

Each is a closed `Prop` of part L14 and is proved.

Part L6 (item #494) gave the machine two steps of the host: it produces the
outcome of a waiting host call, and it terminates the execution with a
status of its own [HOST-2]. When and with what status it terminates are
inputs of the execution, so an environment may terminate the first case at
its first step with status 7. `FirstCaseEnds`, `FirstCaseProgress` and the
second clause of `GuardedDivisionSafe` therefore speak only of executions
the host does not terminate (`m.endedByHost = false`; for
`FirstCaseProgress`, at every machine of the execution). Read whole, each
says that the execution ends with status 0 or the host terminates it. The
owner chose this form on 2026-12-15 over restricting `Env.unordered`, which
the safety statements of part L1 and the statements of part L12 also read.
The first case calls no host function, so the host's production never
steps in it. `proof/Fixtures/FirstCase.lean` runs that termination: the
host's step at the start ends the execution with status 7.

| Proposition | What it says |
| --- | --- |
| `FirstCaseParses` | The bytes derive `firstCaseTree` [GRAM-1, GRAM-2]. |
| `FirstCaseAccepted` | The bytes parse, GIVE-1 finds no failure, and WAIT-3, SHARE-2 and SHARE-1 reject nothing in the views read from the tree. |
| `FirstCaseReachable` | Two schedules are reachable with every order open, and no execution passes both. In the first, the child's step that begins its atomic statement leaves the state at 0 with the root's statement not yet in effect, and the child's next step waits there. In the second, the root's statement has taken effect before that step, and the state is 1 before it and after it. In every order of the inputs no machine comes after a step of each kind. The proof of that last part rests on `StepsAppendToTheTrace` (part L1): each step of an execution only appends to the trace. |
| `FirstCaseSafe` | `SafeRuns` holds for every `env`: no reachable machine under `env.unordered` has a stuck strand or a race. |
| `FirstCaseNoStall` | For every `env`, no reachable machine under `env.unordered` is an `AllWait` stop: no strand steps, the execution has not ended, and every strand that has not completed waits for an atomic statement or for another strand, at least one of them [EXEC-8]. It says nothing of strands that wait on one another while another still steps. |
| `FirstCaseEnds` | For every `env`, every reachable machine under `env.unordered` at which no source steps, and that the host did not end by terminating the execution, has ended with status 0, and its trace has the shared object's end of life after every end of a handle of it and before the end (`lifeEndsBeforeEnd`). |
| `FirstCaseProgress` | Every `Fair` execution under `env.unordered` that the host never terminates passes a machine whose shared state holds 1, then one where it holds 2, and ends with status 0. Its schedule names at each step a strand or one of the host's two steps. Its trace holds, in this order, the start, the root's atomic effect, the child's atomic effect, the end of one of the child's handles, the join, the object's end of life and the end. An atomic effect's event carries no value, so the values come from the stores. |

[FirstCaseFacts.lean](../../../proof/Whitefoot/FirstCaseFacts.lean)
states `FirstCaseFacts` for every environment with every order open. At
every machine of every execution, the state of each ready strand's point
covers what the strand sees there [STATE-1]. This includes machines reached
while other strands step. The kernel checks the
[closure](../../../proof/Whitefoot/FirstCaseProof/FactsClosure.lean) of
machines with their arrival records and witnesses. `factsClosure_covers`
then gives `firstCaseFacts_hold`. `FirstCaseArrivalsCovered` follows by
`covered_arrivals`, including repeated arrivals at the same point.
How `Describes` accounts for writes by another strand between two
arrivals is part L8's
[Several strands and the host's steps](../spec-redesign/LEAN-L8.md#several-strands-and-the-hosts-steps-item-1211).
`FirstCaseFactsOfDescribed` gives `FirstCaseFacts` from it.

Both statements fix the symbolic code. Part L8's `srcCode` reads the same
`firstCaseSource` as the machine to give `firstCaseSym`
([FirstCaseState.lean](../../../proof/Whitefoot/FirstCaseState.lean)).
It supplies the join points and their predecessors. `SPt.of` maps a machine
point to its symbolic point, `referentBinding` identifies the binding
holding a reference, and the history reading is constant. A separate
theorem, [`FirstCaseStatesAsPredicted`](../../../proof/Whitefoot/FirstCasePredicted.lean),
checks the states against [the independent prediction](PREDICTION.md)
and proves that a ready strand reaches each point it names.

Item #1175 covers the first case's symbolic code, facts and division
judgments. Its parts cover arrivals (#1213), the check of one state
(#1214), symbolic rules (#1215), the variants' syntax (#1256), the divisor
read through a reference (#1257) and machine comparison (#1338). Item #762
generalizes these results to the full corpus.

`arrivalsOf` is defined from the machines alone, read from the execution's
start. `Execution` lists the machines newest first, and every statement
reads them through `fromStart`, the one place the list is reversed. An
arrival is a step that brings a strand's running frame to a point with no
release left to run on the way. It reads the store there and the store at
the activation's first arrival. The history comes from `hist`. Each root
is placed by `placesAt`, where `referent` names the binding of a root that
stands for what a reference refers to: a reference parameter's referent is
where that binding pointed at the activation's entry, and the state an
atomic statement's handle reaches is where its binding points at the
arrival. Any other root is the activation's binding of its name.
Each join records the predecessor it was reached from. The library reads
the entry stores and the join edges in one pass over the machines,
`arrivalRecords`, keyed by strand and activation. The runner's state
monitor (`Runs.lean`) takes from `stepArrivals`, the per-step function
that `arrivalsOf` is built on, which steps are arrivals, and keeps its own
entry stores and latest points as it runs, since a fragment's run has
millions of steps and its machines are not kept; it decides STATE-1 at
each arrival in the same pass, under any state setting. For the first case
it takes the strand that stepped from the step itself, places a root that
stands for what a reference refers to by `placesAt` and `referentBinding`,
and keeps a version with no cases apart from the values of its own in its
witness, as `witnessOver` does. Over both schedules it decides every
arrival the library reads from the execution and reports the failure
positions the independent walk of `FirstCaseStates.lean` reports on each of
the fixture's wrong codes. Fixtures check, against values read by hand from the first
case's machines, that `arrivalsOf` gives the same entry stores and the
same edges at the counted loop's header, both from the machines in their
run order and from the list as `Execution` holds it, read through
`fromStart`; that a root standing for what the atomic statement's binder
refers to is placed at the object's state, which holds 1 at the started
context's block entry; and that every other root is its binding.

Item #1213 states the same coverage machine by machine, for any code
([ReadyArrivals.lean](../../../proof/Whitefoot/ReadyArrivals.lean)). A
strand of a machine is `Ready` when the execution has not ended and the
strand has not completed, owes no release or end of life, and is in the
mode that executes its running frame's row. `CoveredRuns` says that at
every machine of every execution each ready strand, read as an arrival at
its frame's point from `arrivalRecords` (`readyArrivals`), is covered by
the state derived for that point. Three statements, proved in
[ReadyArrivalsProof.lean](../../../proof/Whitefoot/ReadyArrivalsProof.lean),
say that this reading leaves no arrival out and adds none:
`ArrivalReady`, each arrival is a ready strand of the machine it arrives
in; `ReadySinceArrival`, each ready strand arrived at its frame at some
step since which its record has not changed, a repeated arrival counting;
and `ArrivalsCovered`, where `CoveredRuns` holds every arrival `arrivalsOf`
reads is covered. The second rests on two facts of part L1's machine,
proved by an instance of the step walk of its own,
[OwnStep.lean](../../../proof/Whitefoot/ConcurrencyProof/OwnStep.lean):
a strand's step leaves its record as it was or advances its count of steps
and keeps it framed (`ownStep`), and the strands of a reached machine have
distinct ids (`strandIds_nodup`, the first conjunct of
`ReachableWellFormed`, proved in `Reachability.lean`).

## Premises

### What the first case settles

| Premise | How it is settled | Class |
| --- | --- | --- |
| The literal bytes are the file's | `lake exe runs` | run |
| The bytes derive the literal tree, and GIVE-1 finds no failure in it | `firstCaseParses`, `firstCase_give` | proved |
| Judgment and execution read one program | by definition: both read `firstCaseSource` | definition |
| Starts, joins and atomic statements come from the source | the rows above; the theorems below for the join | proved for the join; otherwise run |
| The row at the starting call starts a context for `pending` | `firstCase_start_row` | proved |
| The machine starts the context within five steps | `firstCase_starts` | proved |
| Chapter 12's views pass the file and refuse [wait3-neg-callee-does-not-wait](../../../tests/conformance/cases/wait3-neg-callee-does-not-wait.wf) with WAIT-3 | `firstCase_views_pass`, `refusedCase_views_reject` | proved |
| The refused case's bytes derive the tree the views refuse | `refusedCaseParses` | proved |
| The atomic statement completes into an edge to the join point of `pending` | `firstCase_atomic_edge` | proved |
| The join point joins `pending`, and its edge ends the scope of `pending` and `handle`, releases `pending` and goes to the counted loop's update | `firstCase_join_row` | proved |
| That join is the only one of the code | `firstCase_join_scan`: over every statement position of both functions and phases 0 to 9, the only row whose first control, after the writes before it, joins is that join point's; `firstCase_no_whole_starts`: neither function starts a call as a whole statement | the two theorems proved; that together they cover every row is a source reading of `sourceRowWith` |
| A tree with one production renamed and the same tokens is not derived | `firstCaseMut_item_refused`, `firstCaseMut_not_derived` | proved |
| An activation joins its contexts before it leaves (`ChildrenJoinedBeforeLeave` in `Realize.lean`) | implied for this code by `FirstCaseSafe`, which has no stuck step at all | source reading |

The kernel proved each of these theorems with Lean's standard axioms only.
The checks of data are `decide +kernel`; `firstCase_join_scan` runs under a
heartbeat limit raised to 4,000,000, as part L2's table checks do, and the
others under the default.

The source reading behind the join's uniqueness: `sourceRowWith`
(`proof/Whitefoot/Rows.lean`) makes a `joinOne` only in its arm for phase 5,
whose row the scan reads at every position, and a `join` only in
`returnWith`, when `startsWhole` holds of the function's body.
`returnWith` is also reached behind a continuation, after a read of the
returned value or a call, which the scan does not look into; no theorem
states that the scan reads every row that can join. The scan reads the
rows of the root context's first activation; an activation enters a row
only through its places.

The bytes derive the tree by the worked example's route. The facts the
kernel checks of a literal record (`LitFacts` in
[LiteralRecord.lean](../../../proof/Whitefoot/SyntaxProof/LiteralRecord.lean))
are its tokens, its items as derivations of `item`, the lower words its
lines begin with, and its segments for each choice of which of those words
start one. From those facts, `RecognitionExact` and `GrammarUnambiguous`
give the derivation. The worked example, this file and the refused case
are three such records. This file's only column-zero word is `fn`, so it
has two choices where the worked example has eight.

### Values that stand in for later parts

For each remaining input, the part that supplies it must show agreement at
the points listed. For `shared_new` and `shared_share`,
`FirstCaseProof/Prelude.lean` compares the source walk after steps 1 and 4
with the ordinary calls after steps 3 and 6. It checks the state, handle
identity and count, destination values and ordered accesses at both points.

| Value | Stand-in | Rule | Owner | Points used |
| --- | --- | --- | --- | --- |
| `operation` | part L5's `tableOperation` with the canonical NaN rule, plus the row of `std::process::exit_status` | OP-17, HOST-1 | L5; the host row with the appendices' declarations | guard `!=` at `wait_until_set [0]`; `main [2]` |
| `callee` | functions of the source by name; PRE-1 resolves `shared_new` and `shared_share` to the same object operations used at supplied entries. The host operation is `exit_status` | PRE-1, EXEC-2 | L13 (#762) for the source view, L6 for the host | `main [0]`, `[1,0,0]`, `[1,0,1]`, `[2]` |
| `release` | the bindings of the case that are live on an edge that leaves them, each with the derived walk of its type (`firstCaseLive`, `releaseWalk`) | STOR-3 | L4 `releaseParam` over #762's body | every edge that leaves a scope |
| `displaced`, `copyResult`, `discarded` | every assignment is over a held `u64`; whether a result has copy, and the walk of a discarded result, by the spelling of its declared type | WIN-4, OWN-16, STOR-3 | L3's properties and L4's liveness (#762) | the assignments of both functions and the binder's update; both returns |
| `readOnlyTarget` | both handles are `Shared`, not read-only | SHARE-1, SHARE-2 | L3 | `main [1,0,2]`, `wait_until_set [0]` |
| `step`, `outcome` | refuse | — | L4, L6 | none |
| `firstCaseTyping` | the types `u64` and `Shared<u64>` with their property cells and owned parts; a `Shared` handle at both statements; a guard that reaches `u64`; a result with the drop property | TYPE-12, OWN-15 | L3, L4 (#762) | the views of both atomic statements and the starting call |
| `stateParamsOf` | Reads parameter and result types from declarations, literal types from suffixes and binding types from initializers. An atomic binding refers to the state. Creation and sharing use the instantiated PRE-1 result. Other calls use source declarations and appendix B's `exit_status`, all with empty contracts in these programs. | PRE-1, chapter 6, CALL-6, HOST-1 | L3, L6, L7, L13 | `firstCaseSym` and both division variants |
| `firstCaseStateSetting`, `firstCaseDerives` | types are L3's `MT`; the rows' values are `operation`'s, the comparison and truth rows by name and the exact `+`; the derivation is L9's (`ObligationProblem.derives`) and the theory step and least bound are those of `ObligationProblem/Theory.lean` | OP-17 | L5 | every state of `firstCaseSym` |

### Judgments the model does not yet run on a source

| Judgment | Rules | Owner |
| --- | --- | --- |
| Typing of the source | chapter 6 | L3 (#762) |
| The form judgments that need a context | GRAM-6, GRAM-8, GRAM-12, GRAM-14, GIVE-2 | L3, L13 |
| Ownership with `spawn` and atomic events | chapter 9 | settled for this case: `firstCaseCode` realizes chapter 7's bodies ([below](#the-generated-code-realizes-its-program-1942)). The bodies are written by hand; #762 reads them off a source. |
| Calls and effects | WAIT-1, EFF-5 | L6 (#494) |
| Facts for arbitrary source programs | chapter 11 | L8 supplies the symbolic rules. Item #1175 proves coverage and the division judgments for the first case and its variants. Item #762 generalizes the rules and judgments. |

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
  The claim is proved under `Fair` (`firstCaseProgress`, by the walk of
  every interleaving; see `FirstCaseProgress` in the table below). That at
  least one execution of the file is `Fair` is proved
  (`firstCase_fair_exists`), so the statement does not hold for want of a
  fair execution.
  - Since #1180, `Fair` stays as it was, as weak fairness. The model states
    the rest of WAIT-2's promise for a begun statement as `StarvationFree`
    (`Interpreter.lean`), conditional on WAIT-2's premises: at most as many
    contexts as drivers compute for ever (`BoundedComputing`), and every
    statement's block ends (`BlocksEnd`).
    The promise is the two together, and a progress statement that needs it,
    such as one under contention or a join that waits on a contended
    statement, takes both as premises.
    [`Fixtures/Starvation.lean`](../../../proof/Fixtures/Starvation.lean)
    proves, on the contention script whose rounds are atomic statements
    alone, an execution that is `Fair`, meets the premises and is not
    `StarvationFree` (`contention_fair_not_starvationFree`), and another that
    is all three (`contention_served_fair_starvationFree`; commit
    `362ef8710`, `proof` check of fast workflow run 49538933791).
  - Every statement that names `Fair` needs weak fairness alone, and none
    takes `StarvationFree`. Three take `Fair` as a premise:
    `fair_ends_where_bounded` (`FairEnd.lean`), `walk_fair` (`Walk.lean`) and
    `FirstCaseProgress` (`FirstCase.lean`), each over code whose every path
    of steps is bounded. Four conclude that an execution is `Fair`:
    `fair_of_reaches_final` and `fair_firstSteps` (`FairEnd.lean`),
    `firstCase_fair_exists` (`FirstCaseProgress.lean`) and `fair_of_final`
    (`Fixtures/BoundContextSchedules.lean`).
  - The runtime is trusted, without proof, to keep WAIT-2's progress line,
    which promises a context's next step only while at most as many contexts
    as drivers compute without reaching their completion or a legal wait, and
    a begun statement's effect only while, in addition, every statement's
    block ends. `Fair` is required of every execution, so a
    statement under `Fair` is backed by the runtime's promise only on
    executions where both premises hold. They hold of every fair execution of
    the first case at every driver count, since each ends, which counts as
    past every block, and no context computes for ever in one
    (`firstCase_reachesWaits` in
    [FirstCaseProgress.lean](../../../proof/Whitefoot/FirstCaseProgress.lean),
    with `boundedComputing_of_reachesWaits`):
    each ends (`firstCaseProgress`), and `ReachesWaits` counts an execution's
    end as reached, since no strand steps after it
    (`reachesWaits_of_ended`, `FairEnd.lean`). The end must count, as the
    return of the entry leaves the root's strand neither completed nor at a
    wait (`returned_reachesWaits` and `returned_root_runs` in
    `Fixtures/Starvation.lean`).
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
  `2_u64 / value^` in the child's block for `FirstCaseFacts`. Item #1204
  built that variant, with and without the child's guard, and proved what
  the machine does with each. The [division judgments](#the-division-variants)
  use the facts at the operation itself. OP-17 rejects the unguarded
  occurrence and accepts the guarded one under the one derivation.

## The three predictions compared

Item #1173 ran hand-written scripts of the file on the interpreter
([SCHEDULES.md](SCHEDULES.md)). Item #1174 derived its behavior from the
draft alone ([PREDICTION.md](PREDICTION.md)). This work derives the rows
from the source.

| Claim | This work | #1173 | #1174 |
| --- | --- | --- | --- |
| Verdict | the modeled judgments accept it (`firstCaseAccepted`, proved) | — | accepted (source reading) |
| Join | derived after the root's atomic statement, before the loop's update | placed there by hand | at the loop body's end, WAIT-3 sentence 5 |
| Events and values | start; root sets 1; child sets 2 (read from the stores); child's handle ends; join; object's end of life; end | values 0, 1, 2; status 0 | start before the child; root's effect before the child's; child done before the join |
| Schedules | each is reachable and no execution passes both (`FirstCaseReachable`) | both | both reachable |
| Join moved before the root's write | stops, root at the join and child at its guard | legal waits in every interleaving | legal waits, EXEC-8 |
| Status | 0 | 0 | 0 |

The three agree on every claim. Item #1174 also notes that the model
completes the root's statement before the child's takes effect. The trace
above shows that order too.

`FirstCaseStatesAsPredicted` checks #1174's predictions about the symbolic
states. The header has `0 <= index <= 1`, the body has `index < 1` and
the exit has `index >= 1`. The root writes 1. The child has `value^ != 0`
at block entry and writes 2. Each statement drops its shared state root
on exit. The result and facts about it are absent before the join.
The proof also supplies a reachable ready strand for every point checked.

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
| The file's bytes equal the literal | run |
| `FirstCaseParses` | proved on 2026-12-15 (`firstCaseParses`, by the worked example's route through `LitFacts`; commit `ec849a0a9`, `proof` check of fast workflow run 49488449945). The review's "open: #1175" was before item #1192 took it |
| Chapter 12's views pass the file and refuse the WAIT-3 case | proved; the refused case's bytes derive the refused tree, proved on 2026-12-15 (`refusedCaseParses`, same run) |
| GIVE-1 finds no failure | proved on 2026-12-15 (`firstCase_give`, same run); the review had it run |
| `FirstCaseAccepted` | proved on 2026-12-15 (`firstCaseAccepted`, same run) |
| The row at the starting call; the start within five steps | proved |
| Join site, its edge and its scope exit | proved on 2026-12-15 (`firstCase_atomic_edge`, `firstCase_join_row`, same run); the review had them run |
| The only join of the code | the scan and the absence of whole-statement starts proved on 2026-12-15 (`firstCase_join_scan`, `firstCase_no_whole_starts`, same run); that they cover every row is a source reading |
| Status 0 and the event order | status 0 at every end, and the object's end of life after the ends of its handles and before the end, proved (`firstCaseEnds`, #1201); status 0 and the whole order of `firstCaseOrder` proved on 2026-12-15 for every fair execution under every environment (`firstCaseProgress`, commit `b21bbbb21`, `proof` check of fast workflow run 49507579401; see the `FirstCaseProgress` row); the review had it run, one execution |
| Both schedules | proved on 2026-12-15, 07:00 UTC (`firstCaseReachable`, commit `af6ccd152`, `proof` check of fast workflow run 49484971288); each schedule fails the other's check, also proved. The review's "run, in that execution" was one execution that met both of the statement's earlier, weaker conditions |
| The early join stops with both contexts waiting | run, with the join moved by hand in the rows (`Fixtures/FirstCase.lean`); for the variant whose join the rows derive from its source, proved: one execution reaches an `AllWait` stop (`earlyJoin_stalls`, `Fixtures/FirstCaseSafety.lean`, #1201), and every interleaving stops with both contexts waiting (`earlyJoin_stops_walk`; see the early-join row below) |
| Joins elsewhere: two starts joined at the statement naming both; a start in a value initializer's arm joined before its delivery; [wait3-pos-join-before-the-using-statement](../../../tests/conformance/cases/wait3-pos-join-before-the-using-statement.wf) exiting with 6 | run |
| Other source forms: later statements whose edges stay in or leave the starting call's block; whole-statement starts of two conformance cases, exiting as their manifest entries say; atomic blocks left at their end or by `continue`; chapter 12's views on 16 cases against their verdicts, a starting call in a contract clause among them | run |
| The arrivals of the execution equal the points the rows give, read by hand | run |
| `arrivalsOf`'s entry store, the edge the loop's header took and each root's place equal values read by hand from the machines | run |
| The shared state holds 1 and later 2 before the end | proved on 2026-12-15 for every fair execution under every environment (`firstCaseProgress`, commit `b21bbbb21`, `proof` check of fast workflow run 49507579401; see the `FirstCaseProgress` row); the review had it run |
| `FirstCaseSafe` | proved (`firstCaseSafe`, #1201, commit `610aa6f2a`, `proof` check of fast workflow run 49502007033), from one walk of every interleaving ([below](#the-walk-of-every-interleaving)) |
| `FirstCaseNoStall`, `FirstCaseEnds` | proved (`firstCaseNoStall`, `firstCaseEnds`, same run and walk) |
| `FirstCaseProgress` | proved on 2026-12-15 (`firstCaseProgress`, [FirstCaseProgress.lean](../../../proof/Whitefoot/FirstCaseProgress.lean); commit `b21bbbb21`, `proof` check of fast workflow run 49507579401). The kernel walks every interleaving of the file once ([FirstCaseWalk.lean](../../../proof/Whitefoot/FirstCaseWalk.lean), `firstCase_walk`, `decide +kernel`; first proved on commit `11a1cc81b`, run 49503418365, by a walk of its own tests, then with them folded into #1201's walk): at each machine no strand's next step reads the environment or is stuck (`checked`); along each sequence of steps it carries how far the shared state has got, 1 and then 2; at each end, besides #1201's tests ([below](#the-walk-of-every-interleaving)), the trace holds `firstCaseOrder` in order and the state got to 2. `walk_unordered_envFree` makes the walk true under every environment, and `walk_fair` (`Walk.lean`), by `fair_ends_where_bounded`, makes every fair execution stop at an end that passes those tests. The longest execution takes 28 steps and the walk passes 2595 machines (a probe on commit `f7b458f4e`, fast workflow run 49498838663, removed after it ran). The premise is met by at least one execution (`firstCase_fair_exists`, proved on commit `a47ae9ecc`, run 49489162521) |
| The early join derived from the source (`let early = pending;` before the root's atomic statement) stops with the root at the join and the child at its guard, and chapter 12's views pass it | the stop proved on 2026-12-15 for every interleaving (same run): the first case's walk run on the variant, with the same environment, test at each machine, carried phase and number of steps, is false with the first case's test at each end (`earlyJoin_progress_walk_false`) and true with the test that the execution has not ended, the root waits at the join, the child at its atomic statement and the root's atomic statement never took effect (`earlyJoin_stops_walk`), both kernel theorems in `Fixtures/FirstCaseProgress.lean`; one execution and chapter 12's views run |
| Coverage on the two schedules | run at every arrival of the execution `run` picks and one through the second schedule, with witnesses read from the stores and six controls that each break one rule and fail where it matters (`Fixtures/FirstCaseStates.lean`, commit `182b1eb99`, `proof` check of fast workflow run 49542656621) |
| Coverage under every environment and schedule, and agreement with the independent prediction | proved by `firstCaseFacts_hold`, `firstCaseArrivalsCovered` and `firstCaseStatesAsPredicted`. The six controls compare the first failure in the closure with the same failure on an execution. |
| OP-17 at the two divisions | proved by `guardedDivisionDerived` and `unguardedDivisionRefused`. Removing only the guard fact from the guarded code leaves `/defined` unproved in the fixture. |
| The unguarded division variant: a schedule reaches the child stuck at `2_u64 / value^` while the object it holds is 0, so the variant is not `SafeRuns` | proved on 2026-12-15 (`unguardedDivisionStuck`, `unguardedDivision_not_safe`, commit `9918e6557`, `proof` check of fast workflow run 49498725952) |
| The guarded division variant waits at its guard at that point of the schedule, and is not stuck there | proved (`guardedDivisionWaitsAtZero`, `guardedDivision_waitsSchedule_not_stuck`, same run) |
| The guarded division variant: under every environment no execution has a stuck strand, every end has status 0, and every machine reaches an end | proved (`guardedDivisionSafe`, by the walk and `walk_safe`, same run) |
| Each division variant's bytes derive its literal tree | proved on 2026-12-15 (`guardedDivisionParses`, `unguardedDivisionParses`, [FirstCaseProof/Division.lean](../../../proof/Whitefoot/FirstCaseProof/Division.lean), commit `d97269f52`, `proof` check of fast workflow run 49634655992) |
| The first case's script, under every environment: no stuck strand, every end with status 0 after the state held 1 and then 2, and an end reachable from every machine | proved (`blockEnd_safe`, `Fixtures/Walk.lean`, by the same `walk_safe`) |

The machine had every construct the file needs; no step was missing. The
fixture guards failed on commit `b58f5f423` of this item's branch, which
restores the rows from before the derivation. The join guards among them
are now kernel theorems. The fixture guards that still read the rows are
the execution, arrival and corner guards.

### The division variants

Item #1204 wrote two variants of the file in
[FirstCaseDivision.lean](../../../proof/Whitefoot/FirstCaseDivision.lean).
In both, the child's block sets the state to `2_u64 / value^`; one keeps the
guard `value^ != 0_u64` and the other drops it. Each is built from the
file's lines with those lines replaced, and its tree is a literal the
model's own judgment derives. Item #1256 proves in
[FirstCaseProof/Division.lean](../../../proof/Whitefoot/FirstCaseProof/Division.lean)
that each variant's bytes derive that tree (`guardedDivisionParses`,
`unguardedDivisionParses`), by the route of the first case; fixture guards
check that the literal bytes are the lines' and where the lines differ.

- **Unguarded.** The root context's five steps start the child. The child's
  next two steps begin its statement and take effect, the state still 0.
  Its next step, the division, is stuck with "the domain of /'s row does not
  hold at its operands". The proof uses only the schedule lemmas that were
  already on main (`stepsAlong_reaches`, `FirstCaseSchedules.lean`).
- **Guarded.** On that schedule, the child's step that begins its statement
  leaves it waiting at its guard, and the next step is not stuck. A walk
  proves the rest. The kernel follows every interleaving under the empty
  environment with every order open. It tests at each machine that no
  strand's next step reads the environment or is stuck (`envFree`,
  `noneStuck`), and at each end that the status is 0.
  [WalkSafe.lean](../../../proof/Whitefoot/WalkSafe.lean)'s `walk_safe`
  carries the result to every environment. There, an end the host reaches
  by terminating the execution has the host's status, so the second clause
  of `GuardedDivisionSafe` leaves such an end out. It holds of any code and chains
  five theorems of `Walk.lean` (item #1194): `walk_unordered_envFree`,
  `walk_reaches`, `stepStrand_envFree`, `walk_final` and `walk_ends`.
- **The same interface on two programs.** `walk_safe` was applied whole,
  all three of its conclusions, first to the first case's script
  (`blockEnd_safe`) and then to the guarded variant. This is the check that the batch rule of 12-15 asks for: the walk
  and its theorems are used on the first case first, then through the same
  interface on another program.
- **Controls.** The same walk run on the unguarded variant is false with its
  stuck test and true with that test left out. #1175's measurement 1 counted
  2595 machines of the guarded variant, none stuck, and 2599 of the
  unguarded one, four stuck. That is #1175's record `FIRST-CASE-PROOF.md`,
  commit `a8716b8d7` on that item's branch.
- **As judged.** #1175's
  [FirstCaseDivisionFacts.lean](../../../proof/Whitefoot/FirstCaseDivisionFacts.lean)
  reads OP-17's occurrence of `/` from each variant's state at the division
  and judges it. `DeriveSoundAt` reads the obligation on the machine, the
  same way for both variants: where it is derived, no ready strand there is
  stopped by the row's Domain. On the unguarded variant the schedule above
  leaves the started context ready at the division and stopped, so no
  derivation for which that holds derives the obligation, and OP-17 rejects
  the occurrence under every one (`UnguardedDivisionRefused`). On the guarded
  variant OP-17 accepts the occurrence under part L9's derivation of the
  divisor's inequality (`ObligationProblem.derivesValues`). [`guardedDivisionDerived`](../../../proof/Whitefoot/FirstCaseProof/DivisionClosure.lean)
  proves its soundness at this occurrence. The guarded variant's closure
  supplies coverage and excludes copies that could redirect the read.
  The guard excludes zero, a type fact ensures the version has content,
  and the operand proof identifies it with the divisor the row reads.
  `divisionSafe_of_covered` uses these facts independently of
  `guardedDivisionSafe`.
- **Which theory step the first case uses.** The setting uses the real one,
  and the states are computed with the real derivation. Item #1205 tried each
  alone and both together in the kernel's two closures, on GitHub's hosted
  Linux machines. The table gives the build of the two closures' modules and
  the largest process of that build. The first reading of the theory step is
  run 51467426654 of the temporary workflow `tmp-lean.yml`; the other three
  arrangements and its second reading are run 51468316633.

  | Change | Build | Peak |
  | --- | --- | --- |
  | none | 166.7 s | 4,631,532 kB |
  | theory step | 142.0 s and 182.5 s | 4,657,480 and 4,697,216 kB |
  | derivation | 163.8 s | 4,695,736 kB |
  | both | 139.5 s | 4,716,700 kB |
  | both, on this item's later commits | not compared, since other modules were rebuilt too | 4,703,016 to 4,780,068 kB |

  The spread of one arrangement between two runs is as large as any
  difference between arrangements, so the times show no slowdown. The peak
  rises by 2 % to 3 %. These runs precede the split of each closure into six
  parts, and every arrangement in them, the one without a change included, is
  above the 4 GiB per proof process that the limit on these closures names.
  With the six parts and both changes, every part is within the limit: the
  largest peaks at 3,631,408 KiB
  ([measurement 8](FIRST-CASE-PROOF.md#measurement-8-the-parts-with-the-real-derivation-1205)).
- **Time.** The whole `proof` job took 141 s on the commit with the
  schedule proofs alone (fast workflow run 49497548600). It took 168 s on
  the commit that adds the walk and `walk_safe` (run 49498725952). Which
  Lean builds each run restored is not recorded here, so the 27 s between
  them bounds nothing. It is near the 20.5 s #1175 measured for a walk of the
  first case with heavier tests, but the walk module's own time is not in
  the records the engine keeps.

### The walk of every interleaving

Item #1201 proved `FirstCaseSafe`, `FirstCaseNoStall` and `FirstCaseEnds`
from one walk ([FirstCaseWalk.lean](../../../proof/Whitefoot/FirstCaseWalk.lean)),
and item #1200 added the tests of `FirstCaseProgress` to the same walk.
The theorem covers every interleaving of `firstCaseCode` from its start,
under the empty environment with every order open, to 40 steps. It passes
5605 machines, and the longest execution takes 36 steps. The kernel checks
the walk's top to depth 18, and the walks from there in 24 parts, in four
modules that import none of each other, carrying the phase into each part
([WalkSplit.lean](../../../proof/Whitefoot/WalkSplit.lean)). The
[headroom study](../test-economy/lean-headroom.md) records why the original
single reduction was split.

- **At each machine** it tests `checked`
  ([WalkSafe.lean](../../../proof/Whitefoot/WalkSafe.lean)): no strand's next
  step reads the environment, none is stuck, none takes more than one host
  effect, and the host has not ended the execution. The empty environment
  names no termination, so the walk follows every source's step without the
  host's. The same walk tests what the waiting context and the realization
  need, and each proof reads its own part.
- **Along each sequence of steps** it carries how far the shared state has
  got (`firstCasePhase`): 1 once it has held 1, then 2 once it has held 2.
  Since #1943 it also carries the creations its path ran and whether each
  begin was at its object's creation type (`Created.next`), which the test at
  the ends reads and the realization's facts of the machines passed take.
- **At each machine where no strand has a step** it tests
  `firstCaseEndsWell`: the execution ended with status 0;
  `lifeEndsBeforeEnd` holds of its trace; `racesE`
  ([RaceByEvents.lean](../../../proof/Whitefoot/RaceByEvents.lean)) finds no
  race in it; its trace holds `firstCaseOrder` in order; and the phase is 2.
  The safety reads the first three through `firstCaseEndsWell_safety`, the
  progress the status, the order and the phase through
  `firstCaseEndsWell_progress`.
- **To every environment.** `walk_safe` carries the walk to every
  environment with every order open. Every machine an execution reaches
  there is one the walk reaches, or the host's termination of one
  (`reaches_empty`, `path_empty`): no strand of the first case waits on a
  host outcome, so the host produces none, and another environment adds at
  most the host's termination as the last step. `walk_safe` gives that no
  reachable machine has a stuck strand, that every end the host did not
  reach by terminating the execution passes `firstCaseEndsWell`, and that
  from every reachable machine some execution ends. The progress carries it
  with `walk_unordered_envFree` and then `walk_fair` (`Walk.lean`), for a
  fair execution the host never terminates.
- **Races.** A race of a reachable machine's trace would be a race of the
  trace of an end reached from it (`prefix_of_reaches`, now public beside
  `stepsAppendToTheTrace`, and `race_of_prefix`), which `racesE` would find
  (`racesE_of_races`).
- **`FirstCaseNoStall`** follows from `FirstCaseEnds`: an `AllWait` machine
  has no step and has not ended.
- **Controls** ([Fixtures/FirstCaseSafety.lean](../../../proof/Fixtures/FirstCaseSafety.lean)).
  The kernel proves that the early join reaches an `AllWait` stop
  (`earlyJoin_stalls`, its axioms checked in that file). The same walk of
  the early join is false, and true with a test at the end that only the
  stop where both contexts wait passes (`earlyJoin_progress_walk_false`,
  `earlyJoin_stops_walk`, kernel theorems of
  [Fixtures/FirstCaseProgress.lean](../../../proof/Fixtures/FirstCaseProgress.lean)
  that replaced #1201's native guards of the same walks). `lifeEndsBeforeEnd` holds of the first case's execution
  and fails with the end of life dropped, moved before the handles' ends, or
  with the end moved before it.
- **Time.** The whole fast `proof` job took 216 s (commit `cf60e476f`, run
  49501231911, which failed in a fixture after the walk's module built) and
  213 s (commit `610aa6f2a`, run 49502007033). #1204's last fast `proof`
  jobs took 141 to 168 s. Which Lean builds each run restored is not
  recorded here, so the difference bounds the walk's cost only loosely; the
  walk module's own time is not in the records the engine keeps.
  Measurement 2 of #1175's record `FIRST-CASE-PROOF.md` (on that item's
  branch) put the same tests, in two walks, at 20.5 s and 43.2 s of the
  kernel's time. With the progress tests folded into the walk, the whole
  fast `proof` job took 211 s (commit `b21bbbb21`, run 49507579401); the
  same caveat holds.

### The generated code realizes its program (#1942)

`firstCase_realizes`
([FirstCaseRealizes.lean](../../../proof/Whitefoot/FirstCaseRealizes.lean))
proves `RealizesProgram` of `firstCaseCode` under every environment, from the
walk that gives safety and progress. So the statements about chapter 7's
judgment and those about the machine speak of one code. The bodies it is
judged against ([FirstCaseBodies.lean](../../../proof/Whitefoot/FirstCaseBodies.lean))
are written by hand, node for node with the rows, each binding in a scope of
its own. `firstCase_realizesCalls`
([Fixtures/FirstCaseCalls.lean](../../../proof/Fixtures/FirstCaseCalls.lean))
proves chapter 9's relation, `RealizesCalls`, of the same code.

This took the changes to the rows that
[the list of what they derive](#one-program-one-reading) names. Before them
the walk passed 2595 machines in at most 28 steps, and
[Fixtures/RowsAgainstRealization.lean](../../../proof/Fixtures/RowsAgainstRealization.lean)
listed twelve differences between the rows and the bodies, at eleven points.
It now lists none, and it still finds the difference in a table that leaves
out an assignment's release and in one that consumes a copy result at a
return. Part L4 had earlier proved the relation of a hand transcription of
the case; that check is retired.

| Module | Time | Peak of its process |
| --- | --- | --- |
| `FirstCaseProof.WalkPart0` | 52.1 s | 3 786 356 KiB |
| `FirstCaseProof.WalkPart1` | 52.9 s | 3 759 880 KiB |
| `FirstCaseProof.WalkPart2` | 46.5 s | 3 586 780 KiB |
| `FirstCaseProof.WalkPart3` | 41.8 s | 3 725 868 KiB |
| `FirstCaseWalk`, the top and the join of the parts | 10.1 s | 3 389 704 KiB |
| `FirstCaseRealizes` | 1.5 s | 1 883 120 KiB |

Each is the time and the peak of one `lake build` of the module with its
imports built, on an EPYC 7763
([workflow run 51540100468](https://github.com/Ming-Research/Whitefoot/actions/runs/51540100468)).

### The waiting context across the root context's steps (#1197)

Item #1197 proves two frame statements of part L12 for every program, then
uses them on the first case and checks the same use on a second program.

- **The general lemmas.** `FrameRecords` and `FrameWrites`
  (`ConcurrencyLemmas.lean`) are proved by `frameRecords` and `frameWrites`
  in [FrameStep.lean](../../../proof/Whitefoot/ConcurrencyProof/FrameStep.lean).
  A step of one strand changes no other strand's record but those it starts,
  no object's record but those its events name, and what a place holds only
  under a place one of its events writes or consumes, or in a binding of an
  activation it begins or ends. Both rest on one walk over every kind of step,
  [StepWalk.lean](../../../proof/Whitefoot/ConcurrencyProof/StepWalk.lean),
  which `MemberRestrict.lean` now shares for its own facts and for
  `StepsAppendToTheTrace`. The relation it carries holds of every reachable
  machine through an invariant (`FrameStep.Inv`): every binding that holds a
  value belongs to an existing activation, and every activation, strand and
  frame lies in an origin its parent's count of starts covers, so an
  activation a call, a start or a member begins is new.
- **The first case.** `FirstCaseWaitingChildKept`
  ([WaitingChildKept.lean](../../../proof/Whitefoot/WaitingChildKept.lean)):
  across every step of the root context while the started context waits at
  its atomic statement, that context's record is unchanged (`frameRecords`),
  every binding of its frames' activations keeps its value (`frameWrites`,
  through `inFootprintB_iff` and the walk's test `bindingsApart`), and a step
  that writes the shared state makes the guard true from false. The walk of
  every interleaving runs that test at each machine (`childKeptAt`, folded
  into `firstCaseNode`).
  `FirstCaseWaitingChildMet` shows the situation is reached: the first
  schedule, the child's step that begins its statement, then steps of the
  root context reach its write of the state while the guard is false, and
  the write makes it true.
- **Controls** ([Fixtures/WaitingChild.lean](../../../proof/Fixtures/WaitingChild.lean)).
  On the step the met schedule reaches, the walk's test of one step
  (`childKeptStep`) passes, and fails on the same step with one more event
  that writes a binding of the waiting context's activation, and on the same
  step with the state unchanged, where the guard stays false.

#### The relay program: question and criterion, written before measuring

The second program is
[share-pos-guard-progress-through-relay.wf](../../../tests/conformance/cases/share-pos-guard-progress-through-relay.wf),
which #1175's research chose: the started context waits in `consume` above
`relay`'s frame and holds handles of two objects, while the root context
writes `cell`'s state from inside `run`.

- **Question.** Can the kernel walk every interleaving of the relay program,
  testing `childKeptAt` at each machine, within the cost a proof build can
  carry on every run?
- **Comparison.** A temporary probe first counts natively the machines that
  walk passes and its longest execution. Where the count is at most 20 000
  machines, the probe times the kernel's check of the walk (`decide
  +kernel`) by elaborating the theorem and reading the clock around it, as
  #1175's measurement 2 did; above that it skips the kernel, so that the
  fast `proof` job stays within its time limit. One run of the fast `proof`
  check reports the numbers; the probe is removed after it.
- **Criterion.** The kernel walk is taken if its check takes at most 60 s.
  Otherwise, or if the probe skips it, the evidence for the relay is the
  native walk, a fixture `#guard`, of class run.

#### The relay program: what the probe gave

- **Numbers.** The probe ran once (commit `d58b2aba7`, `proof` check of
  fast workflow run 49520282694, then removed): the walk passes 104 628
  machines, 40 times the first case's 2595, and its longest execution takes
  45 steps. The native count and walk took 1161 ms together, and the walk is
  true. The count is past 20 000, so the probe did not run the kernel.
- **Decision.** By the criterion, #1197 kept the native walk as the relay's
  evidence for `RelayWaitingChildKept` and left the statement open. Item
  #1209 replaced both: the kernel checks the distinct machines, and the
  statement is proved ("The relay program: distinct states", below).
- **Proved on the relay.** `RelayWaitingChildMet` (`relayWaitingChildMet`,
  kernel): six steps of the root context, three of the started context and
  two of the root context reach the root context's write of `cell`'s state,
  with the started context in `consume` above `relay` and its guard false;
  the write makes it true. The fixture also checks that the started context's
  running activation holds handles of both objects there, and the two
  controls fail on the relay's step as on the first case's.
- **The first case's walk.** With `childKeptAt` folded in, the whole fast
  `proof` job took 218 s (commit `93af4ecad`, run 49518756996), against
  211 s before (commit `b21bbbb21`); the caveat about restored builds above
  holds, so this bounds the added test only loosely.

#### The relay program: distinct states (item #1209)

Written before the run.

- **Question.** Can the kernel check `RelayWaitingChildKept` when each
  distinct state is taken once, at a cost a proof build can carry on every
  run? A state is the machine with its trace reduced to its external history
  and every strand's count of steps reset (`Machine.forget`), compared by
  `Machine.sameKeyB`, with the functions the code fixes put back before each
  test and step (`Machine.fixUp`).
- **Comparison.** Two probes, `RelayKeysCount.lean` and
  `RelayKeysKernel.lean`, run as modules of `proof/Fixtures/` in one fast
  `proof` check. The first gathers the states natively and counts them and
  their steps, and checks at all 104 628 machines of the walk that a step
  from the reduced machine records the events the step itself does. Where
  gathering needs at most 1 000 states, the second has the kernel gather and
  check them with the walk's own test (`relayNode`), by `decide +kernel`,
  between two readings of the process's peak memory.
- **Criterion.** The check over distinct states is taken if the kernel
  accepts it in at most 60 s with the process at or below 4 GiB, the limits
  the walk's own criterion and the first case's closures were held to, and
  the events agree at every machine. Otherwise the numbers decide between a
  smaller state and splitting the check over modules.

**First run** (commit `5429e4f65`, fast workflow run 51385903725, Xeon
8573C). Natively there are 828 distinct states and 1 112 steps between them;
57 of the states have the started context waiting while the root context
steps, and 4 of those steps write the state. The set is closed, and the
events agree at every machine of the walk. The kernel did not finish: after
81 s the build reached the job's memory limit of 13 934 MiB. Gathering
compares each step's machine with every state met so far, and the check of
the gathered set compares it with every state again.

**Second comparison, written before its run.** The same states taken level
by level: a level holds the distinct machines one step from the level before,
so a machine is compared only with those of its own level, nothing is checked
twice, and the test at every level proves the statement by induction on the
length of an execution. The native file reports the levels' sizes. The kernel
checks the first 12 and 20 levels, then all of them in a module of its own.
The criterion stays the one above. If the whole fails it, the prefixes show
how its cost grows.

**Second run** (commit `08ff08d71`, fast workflow run 51386716541, EPYC
7763). There are 46 levels; the widest holds 91 states. The kernel accepts
every level in 26.1 s, the module's process peaking at 5 695 704 KiB (5.43
GiB) from 1 812 444 KiB after its imports. The first 12 levels took 1.7 s and
the first 20, in the same process after them, 8.3 s with a peak of 3 080 380
KiB. The time meets the criterion; the memory, above 4 GiB, does not.

**Third comparison, written before its run.** Three modules, each a process
of its own: every level with machines compared by their strands' frames
before the rest (`sameQuick`); the same without the test at each machine,
which tells the test's cost from the steps' and comparisons'; and the levels
from the twenty-third on, the earlier ones only followed, which is what the
larger half of a proof split in two would cost. The criterion stays. Where
the whole passes, one module holds the proof; where only the half does, two.

**Third run** (commit `aa2c08f63`, fast workflow run 51388039654, Xeon
8573C). The kernel accepts all three; the times are the clock's between the
readings, the memory the process's peak.

| Module | Time | Peak |
| --- | --- | --- |
| Every level, frames compared first | 30.3 s | 6 121 996 KiB |
| The same without the test at each machine | 27.3 s | 5 870 044 KiB |
| The levels from the twenty-third on | 27.4 s | 5 925 588 KiB |

None meets the 4 GiB. Comparing the frames first gains nothing, the test is a
small part, and a split leaves its larger half as large as the whole. The
first case's plain walk took 9.0 s for 2 595 machines (measurement 1's
program, [FIRST-CASE-PROOF.md](FIRST-CASE-PROOF.md), measurement 2), so
about 1 100 steps should cost some 4 s: the comparisons are the likely rest.

**Fourth comparison, written before its run.** Each state carries the number
of steps the root context took on the way to it, and two states are compared
only where these numbers are equal, a comparison of two numerals. Leaving a
pair uncompared is sound: a state may then be kept twice, never lost. The
native file reports how many are. The criterion stays.

**Fourth run** (commit `c71b7dd6d`, fast workflow run 51389167894, Xeon
6975P-C). No state is kept twice: 828 again. The kernel takes 19.0 s and the
process peaks at 4 955 196 KiB (4.73 GiB) from 1 812 620 KiB after its
imports. The first 20 levels of the second comparison took 7.4 s on this CPU
against 8.3 s on the second run's, so the comparisons at different numbers
cost about a fifth. The memory still misses.

**Fifth comparison, written before its run.** Two changes at once: a state
also carries a number read off the order of its store's roots, since states
reached by the same numbers of steps differ mostly there, and only states with
both numbers equal are compared; and the module imports only the code, the
walk's test and the comparison, 116 of the library's modules instead of 149. The native file
reports the comparisons left. The criterion stays.

**Fifth run** (commit `67fb2eed4`, fast workflow run 51390110199, Xeon
8573C). 828 states again, at most 1 958 comparisons and 285 steps that lead
to a state already met. The kernel takes 17.9 s and the process peaks at
4 128 652 KiB (3.94 GiB) from 1 739 036 KiB after its imports. Without the
test at each machine it takes 16.2 s and 3 925 856 KiB.

**Verdict.** The criterion is met: the kernel accepts the levels in 17.9 s,
within 60 s, at 65 644 KiB under 4 GiB, and the events agree at every machine
of the walk (first run). The memory margin is narrow, 1.6 %. About 845 of the
comparisons are of different states, so a number that also reads the order of
`endedBindings` is the next saving if a change of the machine uses the
margin up. The probes were removed after the run; the commits named hold
them.

**The proof.** `relay_levels`
([RelayLevels.lean](../../../proof/Whitefoot/RelayLevels.lean)) is the fifth
run's check by the library's definitions
([Levels.lean](../../../proof/Whitefoot/Levels.lean)). It took 22.0 s and
its process peaked at 4 107 356 KiB (3.92 GiB) from 1 692 944 KiB after its
imports (commit `5c9fd42b7`, whose readings were then removed, fast workflow
run 51392909409, EPYC 9V45), within both limits. `levels_reaches`
([LevelsProof.lean](../../../proof/Whitefoot/LevelsProof.lean)) carries a
true check of any code to every machine an execution reaches. It rests on
`stepBy_forget_events`
([ForgetProof.lean](../../../proof/Whitefoot/ForgetProof.lean)): a step from
the reduced machine records the events of the step itself, which the first
run saw only on this program. So `relayWaitingChildKept`
([WaitingChildKept.lean](../../../proof/Whitefoot/WaitingChildKept.lean))
proves `RelayWaitingChildKept` with no premise.
[Fixtures/WaitingChild.lean](../../../proof/Fixtures/WaitingChild.lean) runs
the same check natively on the relay program that writes 0 for 7 and with one
level too few, which it refuses, and counts the machines and the levels.

**On the corrected rows (#1942).** An assignment now reads and releases the
value it displaces, a return makes its releases before it takes its result
back, and an edge releases every live binding, the `u8`s `seen` of `consume`
and `code` of `main` among them. There are 1081 distinct machines in 56
levels. `relay_levels` took 27.2 s and its process peaked at 5 180 592 KiB
(4.94 GiB) on an EPYC 7763
([workflow run 51600201582](https://github.com/Ming-Research/Whitefoot/actions/runs/51600201582)):
within the 60 s, and 986 288 KiB over the 4 GiB this experiment set itself
before the check was taken. No check enforces that figure. The proof build's
own limit, 13 935 MiB for all its processes together, holds: the `proof`
check of the same rows used 9 088 MiB at most
([run 51600197774](https://github.com/Ming-Research/Whitefoot/actions/runs/51600197774)).

**With a standalone join (#1872).** The return in `run` saves its result
before joining. [Run 52448930959](https://github.com/Ming-Research/Whitefoot/actions/runs/52448930959)
counted 1727 machines in 57 levels, including 646 with the root ready at
phase 14 of `run`. The other 1081 match the previous count. The old
count check failed in that run.

## What other items use of this work

| Item | Uses | Dependency |
| --- | --- | --- |
| #1175 | the source judgments, schedules, machine results and coverage joined in `FirstCaseWhole` | yes |
| #766 | supplies the resolved operations and instantiated result types for creation and sharing | yes |
| #762 | moves the views and rows to the record view, and generalizes to every case the first case's symbolic code, facts and division judgment, which #1175 gives | inherits the views |
| #494 | `ChildrenJoinedBeforeLeave` | none |
| #824 to #834, #777 | nothing | none: their statements hold over any code, and this work adds no constructor of `Control`, `Mode` or `EvKind` |
