# What a successful Lean proof would say

[Overview](DESIGN.md) · [Places](PLACES.md) · [Open obligations](PROGRESS.md) · [Schedules](SCHEDULES.md) · [Prediction](PREDICTION.md) · [First case](FIRST-CASE.md)

This document separates an audit of the inspected draft from a proposed
proof plan. Whitefoot base revision `fc02e246da112feb0686d8a7eaa121cb5a0d9f27`
identifies the draft and Lean sources cited here. The audit is a source
reading and a worked mathematical example. Reproducing it in Lean and
checking the active compiler would be separate experiments.

## First prove a concurrent fragment of today's language

Keep moves, references and calls. Prove their current rules where this
fragment uses them. Keep explicit starts and use the draft's one-object
atomic statements. Defer the alternative service model. This is a proposal
for the order of work. SAFE-1 through SAFE-3 are
[stated for every accepted program](../../../proof/Whitefoot/Safety.lean)
and not yet proved. The
[proof ledger](../../../proof/Whitefoot/theorems.txt) lists isolation of
started strands, atomic exclusion, race freedom and preservation of order
under overlap as open.

### Where the parts meet

The [ownership proof](../../../proof/Whitefoot/OwnProofs/Common.lean)
proves `reached_shape`. Every state reached under its present
[`RealizesProgram` relation](../../../proof/Whitefoot/Realizes.lean)
has just one strand. The [L4 notes](../spec-redesign/LEAN-L4.md) describe
the five controls admitted by `controlMatches`. A statement about the
other strands in this fragment cannot establish what happens when one
strand changes the store while another waits.

The [L12 plan](../../../proof/Whitefoot/Concurrency.lean) already gives the
induction. Given a race-free prefix, prove the next step accesses valid
places and the declared effects cover its accesses. Use separation and
the rules for shared state to extend the race-free prefix by one step.
Extend the ownership invariant to all live frames, including suspended
ones. Show which facts survive a step by another strand. Derive these
premises from the same accepted source and execution at the top.

The [source rows](../../../proof/Whitefoot/Rows.lean) exclude `spawn`
from `callOf`. The [spawnLet case](../../../proof/Fixtures/ConcurrencyCases.lean)
supplies start and join instructions by hand. Use the source rules to
derive both instructions and their positions. A test that supplies them
cannot detect a misplaced join in the translation. The rows now derive
both; [FIRST-CASE.md](FIRST-CASE.md) records the statement built on them.

### The first proof and two separate checks

1. Start with [the block-end case](../../../tests/programs/bound_context_block_end.wf).
   Prove acceptance and exhibit a reachable state with both strands live
   and the child waiting on zero. Prove safety for every interleaving.
   With sufficient resources, no external termination and the stated
   progress conditions, prove the parent sets one, the child sets two
   and the join completes. Moving the join before the first write must
   break this last claim.
2. Keep [the full queue](../../../tests/programs/deadlock_loop_join.wf) as a
   separate check. The producer needs space for its ninth entry. The parent
   joins it before starting the consumer. The [compiler tests](../../../compiler/tests/programs/contexts.rs)
   expect completion for the first case and a deadlock report for this one.
   Draft EXEC-8 admits this stop. A guarantee of [local deadlock freedom](PROGRESS.md)
   for all accepted programs requires changing what the language accepts
   or how it runs this case. A stronger fairness assumption cannot free a
   full queue when the only consumer has yet to start.
3. Later, for automatic overlap, exhibit disjoint writes that
   actually overlap in a reachable execution. Compare every permitted run
   with one that keeps explicit starts and turns off only automatic overlap.
   Require the same final values on completion. Check the [external histories](BASELINE.md#fix-the-comparison-before-proving-it)
   on prefixes too, including when an earlier member never returns.

There is also a separate progress question. Draft [WAIT-2](../../../spec/next/kernel-spec.md)
promises eventual effect for a begun unguarded atomic statement under its
finite-step condition. In the [interpreter](../../../proof/Whitefoot/Interpreter.lean),
`Fair` lets a strand which can step lose that ability before its turn.
If one contender repeatedly releases and reacquires the object, the other's
opportunity can end each time. The latter can wait forever under this test.
State the obligation on acquisition explicitly and check the runtime
against it. This argument concerns the formal premise. It does not establish
starvation in the running system.

### How to run the first experiment

Fix one input file, [bound_context_block_end.wf](../../../tests/programs/bound_context_block_end.wf).
Vary the schedule. Record three separate results.

| Result | Evidence | What remains open |
| --- | --- | --- |
| The machine distinguishes the two join positions | Use a script on the existing interpreter. Exhibit the two waits after an early join. | A script can put the join in the right place by hand. |
| This source program has the stated behavior | Derive acceptance and execution from the same file. Prove safety over every reachable state and progress on fair executions. | Another program using the same constructs may behave differently. |
| A rule works for a class of programs | Replace the fixed input by all accepted blocks of a stated form. Prove the reusable claim and apply it to the file. | Other constructs and their combinations still need proofs. |

[The schedules record](SCHEDULES.md) has the first result. It holds the two
schedules, the early and late joins, the full queue, the input orders and
repeated contention as probes of the existing interpreter.

### What must agree before proofs split

Start with one Lean statement about this file. Use the draft at the
recorded revision and identify any change needed to interpret the file.
Give the acceptance judgment and execution the same parsed program. Name
each missing definition or lemma at the point where the statement needs
it. A statement with explicit premises is useful for planning. The result
for the file must discharge the internal premises.

One group owns that statement and the correspondence to the machine. In
parallel another can explore executions on the existing interpreter and
a third can derive expected behavior independently from the draft. Compare
their predictions before dividing work on ownership, facts and progress.
All groups use the same start state, step relation and event meanings.

| Claim for the file | Evidence to require |
| --- | --- |
| Acceptance | Derive the verdict, the value argument, the waiting call, the single shared target and the unique join from the file. Account for the generic helpers, the one-iteration loop, cleanup and exit. Use a [refused start](../../../tests/conformance/cases/wait3-neg-callee-does-not-wait.wf) to check that the verdict can change. |
| Reachability | Exhibit both schedules. The child can wait while the cell holds zero. The parent can also write one before the child tests the guard. |
| Defined steps and no race | Prove [SafeRuns](../../../proof/Whitefoot/Statements.lean) over every state reached in `env.unordered`. This opens the effect orders and excludes exhaustion. Check each prefix, including those where the child waits. |
| Truth of recorded facts | Derive [arrivals](../../../proof/Whitefoot/StateCode.lean) from the execution and prove that they cover each actual visit. One valuation must satisfy all applicable facts together. Identify a fact actually used and check that omitting its arrival fails the coverage test. |
| Completion | State the progress claim separately. With resources available, no external stop, open orders and a fair schedule, every run must reach the completed join and a normal exit. Show the writes in the successive stores before release. [Atomic events](../../../proof/Whitefoot/Execution.lean) identify the object and the acting strand. The event alone carries no new value. |

At the base revision the [source rows](../../../proof/Whitefoot/Rows.lean)
left `atomic_stmt` outside the model. Derive the join after the parent's
atomic block and before the loop back edge; [FIRST-CASE.md](FIRST-CASE.md)
records the derivation. Compare the result with the
[compiler test](../../../compiler/src/lowering/tests/contexts.rs). Retire
each manual input as its source rule becomes available. As a first test of
ownership, show that the parent's write preserves the waiting child's
frame and handle, while the guard can change.

### Ways to make the experiment fail

[The schedules record](SCHEDULES.md) gives the outcome of each probe below.

- **Join too early.** In the script move only the join before the parent's
  write. Check safety again. Show the parent waiting on the child and the
  child waiting on zero, with no step that changes either wait. Repeating
  this state satisfies [Fair](../../../proof/Whitefoot/Interpreter.lean)
  without completion. This distinguishes legal waiting from progress.
- **Join too late.** The original file exits with zero. As a separate
  variant, read the cell atomically after the loop and encode the result
  in the exit status. The correct join forces two. Delaying the join until
  function exit should also permit one. Check the exact join location in
  the original even if both implementations give the same exit status.
- **Input order.** At the handoff, ask for the child's shared effect next
  while its guard is false. Check whether `stepInTurn` can bar the parent's
  otherwise enabled step. Separate an impossible requested order from a
  program deadlock. Decide how EXEC-7 admits histories before generalizing
  to prescribed inputs. `OrdersCover` checks the lengths of the lists.
  It cannot by itself establish that a requested order can occur.
- **Repeated contention.** Use a separate case where one contender can
  release and immediately reacquire an object. The file has no such loop.
  Its completion would leave the general WAIT-2 acquisition question open.

[The existing search](../../../proof/Fixtures/Concurrency.lean) returns
final states and has a step limit. A proof by enumeration needs a set
containing the initial state and closed under every allowed step. Prove
the checks on all its members and show that the set covers every reachable
state. A final state can be a deadlock. Search exhaustion proves nothing.
A finite search of successful steps alone cannot rule out infinite delay.
Check the resulting theorem against the [allowed axioms](../../../proof/Whitefoot/theorems.txt).

### How a failed proof changes the draft

Review the first evidence after roughly four hours of work, sooner on a
counterexample. This is a planning estimate. Bring the exact statement
and its remaining premises, the two schedules or the first missing step,
the control cases and the proposed progress condition. Mark each result
as a source reading, a run, a checked proposition or an open obligation.
Decide the next work from that evidence.

| Finding | Next action |
| --- | --- |
| A definition is missing | Identify the rule and the smallest shared definition needed to express it. |
| A lemma is missing | Name the premise, the part that supplies it and where the top proof uses it. |
| A claim is false | Preserve the counterexample. Check the source, the model and the proof statement separately to locate the discrepancy. |
| Two readings of a rule differ | Show a program or trace on which they disagree. Compare repairs by the programs and behaviors each admits, the cost of implementation and the promised guarantees. |

Resolve changes to accepted programs or observable behavior through the
specification process. Keep the distinguishing example and revisit every
dependent statement, case and implementation affected by the choice.
Do not weaken a claim or assume a premise just to finish its proof.
Continue independent work while only the affected claims wait.

Before expanding, use a general lemma in the fixed proof. For example,
locate the join for blocks with an unused bound result and no early exit
in the suffix. Test the same interface on a [block that uses its result](../../../tests/conformance/cases/wait3-pos-join-before-the-using-statement.wf).
Then extend it to early exits and repeated iterations. Keep an explicit
list of remaining assumptions until each has a proof or a named place
in the trusted base. The fixed file alone cannot justify the general rule.

## Start from actual executions

At point p let R(p) be the set of concrete arrivals. Each includes the
current storage, the activation and relevant control history. Let S(p) be
the checker description there. Its meaning consists of all concrete
arrivals that can be represented by the symbols and guarded facts.

```text
for every a in R(p)
    there exists one valuation v for a
        that agrees with the required concrete observations of a
        and makes every applicable fact in S(p) true together
```

Equivalently, R(p) is contained in the meaning of S(p). The checker can
admit too many states in its approximation and lose the ability to prove
a safe access. Omitting a real state can justify an unsafe operation.
Changing the valuation separately for each fact would let mutually
inconsistent facts pass.

The observations include the live typed store, relevant branch and loop
choices, call-entry values still denoted by a contract, and the meaning of
any actual event identity used in a proof. Distinguish a name denoting an
observed input from an auxiliary witness introduced only to describe a
set of current stores. The former must agree with the observation. The
latter can be existentially hidden.

```text
x = read_number_in_0_to_9()
y = x + 1
x = 0
```

One description keeps an old symbol t and states `0 <= t <= 9` and
`y = t + 1`. Projecting t away yields `1 <= y <= 10`. For a real arrival
with y equal to 6, claiming that t equals 3 and retaining the equation
cannot work. If two old values yield the same current observation, either
witness may work after projection, unless an entry condition or an observed
history still distinguishes them. A truly unused old value needs no assigned
storage or permanent proof history. Follow dependencies through guards,
relations, postconditions and retained obligations as well as assignments.
An SSA reachability walk over executable uses alone can miss a proof use.
Discarding a dead witness should preserve or weaken the description, never
strengthen it. This is a statement about the meaning of the abstraction.
An implementation can keep more history to simplify an induction.

## A join that can lose a condition

The intuitive intersection rule is sound for facts proved on both inputs.
A richer checker can keep a fact from only one input under a condition.
The dangerous step is **later reuse of the conditional bound**.

The [draft, STATE-1 through STATE-4](../../../spec/next/kernel-spec.md)
retains branch conditions. Its STATE-4 also constructs an unconditional
bound from a state form and a nonpositive margin. At this revision the
[Lean model](../../../proof/Whitefoot/StateJoin.lean) keeps noncommon facts
under a condition in `join`. The `stateForms` filter excludes the join
source and takes a relation with its constant without testing
`f.cond.isEmpty`. The ordinary input calculation uses `plainRelsWhere`,
which *does* check that condition. In `joinBounds` a nonpositive margin
can use the inherited constant directly, record an unconditional bound when
all terms are joined and carry a form for later use.

Here is a small candidate witness for the inference. Use independent inputs,
unsigned bytes with `x >= 1` and `y <= 254`, and mathematical integers for
the symbolic differences.

```text
if x < y { flag = 1 } else { flag = 0 }      // join J
if q { x = x - 1; y = y + 1 }               // join K
observe(x, y, flag)
```

At J the true input justifies `x₀ - y₀ <= -1` under its own condition.
The other input does not. K has two different possible versions of both
x and y. Across its two inputs `x₁ - x₀ <= 0` and `y₀ - y₁ <= 0`.
Even when both bounds are exact, adding them proves only that the difference
did not increase. It cannot supply the missing starting inequality.

| Initial x,y | q | After K | Was x < y true at J? | Is x < y true now? |
| --- | --- | --- | --- | --- |
| 4,5 | false | 4,5 | yes | yes |
| 5,5 | false | 5,5 | no | no |
| 5,5 | true | 4,6 | no | yes |
| 8,5 | true | 7,6 | no | no |

If the first arm's bound is admitted as an unconditional starting constant,
the margin is 0 and the shortcut can infer `x₁ - y₁ <= -1`. The second
and fourth rows refute that inference. This also explains why an example
with a second **literal no-op on both edges** is a poor test. It creates
no fresh joined x and y for this shortcut. The false edge of K in the
table does nothing, but its sibling changes both.

First test the rule with a constructed fork containing the guarded fact
and both genuine transition bounds. Then trace the source example through
condition creation, normalization, value naming, connected facts and actual
bound selection. A failure to build the state from that source weakens the
source-level claim. It does not justify a lemma taking a guarded fact as an
unconditional premise. Also try a non-strict comparison and a third join
that uses only the carried form. Use a suffix requiring the disputed bound,
for example indexing a length-y array at x. Reject it when x equals y is
possible. Keep a positive control in which every predecessor really does
establish the bound.

A conservative repair is to admit unconditional starting constants only
from unconditional facts and previously justified unconditional carries.
A guarded expression can be a template for a fresh bound proved across
**all** live predecessors. Alternatively carry its guard through every use.
Prove any eliminated edge unreachable with a sound derivation. Check common
fact identity, branch condition and version substitution together. Preserve
the condition when several occurrences of a syntactic form have different
constants. Taking their smallest constant unconditionally is unsound.

The model now takes the conservative repair: `stateForms` admits only
unconditional facts and carried forms, each true in every input. Under
`TransfersExtend`, `joinBoundsHold_of` proves each bound a join records and
each form it carries true at an arrival that took a covered input
([LEAN-L8.md](../spec-redesign/LEAN-L8.md), "The bounds and the forms of a
join"). The runs exercise the example with `joinProbe`, a loop of three
joins with values on both sides of `x < y`.

## What is proved and what is open

At the inspected revision the [theorem table](../../../proof/Whitefoot/theorems.txt)
lists `JoinKeepsCovered` and `JoinBoundsHold` as **open**. Their
[statements](../../../proof/Whitefoot/StateStatements.lean) are definitions
of propositions. In particular carried forms have their own truth condition.
The [coverage list](../../../proof/Whitefoot/coverage.txt) identifying
STATE-4 says that text is modeled. It does not certify those theorems.

Lean checks that a conclusion follows from its formal premises. If the
unsafe join is reachable in a faithful instance with all hypotheses
satisfied, the corresponding universal coverage claim is false. A sound
proof cannot establish it. A different theorem may be true if the instance
omits those arrivals, assumes the desired lemma or models a corrected rule.

For a concrete example, `Describes` once took an argument `arrivals` and
quantified over its output. A function returning an empty list made it
true for any execution. Item 1211 removed the argument: `Describes`
([ReadyArrivals.lean](../../../proof/Whitefoot/ReadyArrivals.lean)) now
quantifies the strands of every machine that execute a row next, which
`ArrivalReady` and `ReadySinceArrival` show are exactly the execution's
arrivals, independently of the symbolic checker. The
[L8 handoffs](../spec-redesign/LEAN-L8.md) already identify the need to
connect machine steps, entries and returns. The [skeleton](../spec-redesign/SKELETON.md)
calls for concrete top theorems and discharge of internal hypotheses.

## Work from the claims down

Keep four views separately reviewable. The following allocation is a
proposal for the rewrite, with one definition of each shared concept.

| View | Question | Independent check |
| --- | --- | --- |
| Execution | Which histories can this source produce, including input, exit, waiting and divergence? | Run a small-step reference on distinguishing traces. No proof facts are machine steps. |
| Acceptance | Which obligations must hold, and exactly how does the terminating checker decide them? | Check positive and negative cases and compare the same derivation with the executable checker. |
| Implementation | Which target layouts, worker histories and optimizations realize the source? | Show trace refinement, preservation of required progress, memory safety and correct reclamation. |
| Environment | Which behaviors may opaque operations and resource providers exhibit? | State the allowed histories, aliasing, failure, progress and cancellation contracts and exercise adverse implementations. |

Keep source-visible objects and operations ordinary across the environment
boundary. This split does not create a privileged source type for I/O.
It identifies what a proof assumes. The current active specification, the
draft beside it, the Lean model and the shipping compiler can disagree.
Maintain a single map from each agreed judgment to its formal statement,
cases and implementation. A passing comparison cannot decide which text is
right. The [draft switch rules](../../../spec/next/README.md) retain authority
until explicitly changed.

1. State SAFE-1 (defined steps or specified stops), SAFE-2 (coverage of
   every real arrival) and SAFE-3 (no conflicting unordered accesses)
   over one concrete accepted program, initial machine and allowed
   environment. Give observations including infinite traces a meaning
   independent of the optimizer. Keep local deadlock freedom and
   implementation refinement as additional, separately named claims.
2. Fix the constructors at the top first. Derive arrivals from actual
   executions. Prove entry, successor, branch, call and return correspondence
   by induction on concrete prefixes. Establish a call's requirements at
   entry and its postconditions at each actual normal return. A recursive
   call may use a contract under this induction. No hypothesis may assume
   all returns already satisfy it. For loops prove the base and every back
   edge before assuming the header summary. This argument establishes
   partial correctness.
3. After the block-end proof, extend coverage one case at a time. Exercise
   inputs, both arms of a branch join, an array bound, a call with output,
   a repeated loop, a recursive return and an external failure. Require
   witnesses for each outcome. Include a false guarded bound and an omitted
   arrival as negative controls.
4. If the [alternative dispatch design](SERVICE.md) is tried later, check
   an outstanding receive, withdrawal and finite capacity. Relate service
   obligations to actual waits. Compare overlapping and disjoint decisions
   with permitted sequential choices. Check lost wakes and closed waits.
   These are experiments for that proposal alone.
5. Grow only across interfaces that the concrete statement uses. Track
   theorem dependencies, open premises, the allowed axiom set and the
   executable correspondence independently. A use of an abstract solver
   needs a sound concrete instantiation. Checking arbitrary extra axioms
   are absent does not remove assumptions in a theorem's parameters.

This strategy reuses local lemmas that discharge an actual premise. It moves
composition risk forward. The top statement should mention exactly which
parts of the compiler, checker, runtime, allocator, host and target remain
trusted. Even a completed source proof leaves a gap to a binary unless the
correspondence and target obligations are discharged. The practical prospect
is good enough to try the small instance. The size and feasibility of the
complete proof, especially progress, concurrent storage and the connection to
generated code, remain unknown.
