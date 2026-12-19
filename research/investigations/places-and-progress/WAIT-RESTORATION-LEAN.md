# Restoration duties and an all-wait state

The candidate from #1217 §8 excludes an all-wait state in the draft's
execution model. The target is the whole execution. A closed set of waiting
strands can still coexist with another strand doing work, as considered in
[the closed-wait study](PROGRESS.md). The proposed rule uses conditions on
state types and restoration duties in function signatures. It permits the
starter to give a duty to a child at start (#1217 §5 1a). The compiler
side of the same proposal, checked against the new checker's derivation, is in
[the prototype evidence](WAIT-RESTORATION.md).

## Statement and its inputs

[`Safe4`](../../../proof/Whitefoot/WaitRestoration.lean) is a Lean proposition.
It asks that, after the candidate judgment passes and its source view agrees
with L12, every machine reachable from `Machine.start` under `env.unordered`
by the finite-step relation `Reaches` fails `AllWait`. Opening
the effect orders and disabling exhaustion follows the existing definition
of `Env.unordered`. Host result values, overlap selection and host termination
remain environmental inputs. Ordinary model safety is a separate premise.
The proposition uses neither weak fairness nor starvation freedom.

A declaration identifies a state type and a condition over the state and
the values a waiter reads outside it. Each `keeps` or `establishes` claim
ranges over those other values and over the permitted changes at the exit
being checked. Creation can open a duty. A block that cannot show it keeps
the condition is treated as a possible break. A stable handle place is
required for an ordinary restoration. Merely having another handle of the
same type gives no right to discharge the duty. A call's contract provides
the duties it takes and returns after substituting the actual places. A
start can instead transfer a duty to the corresponding value parameter of a
child, given evidence that the argument names the same object. A strand
carrying a duty may not start a guarded statement or reach a source join.
An edge losing a responsible place also requires that its duty be discharged
or transferred. The candidate guard judgment refuses helper calls and
one-word cell reads, as [the guard comparison](#guards-the-judgment-refuses)
below checks. Draft [SHARE-2 and SHARE-3](../../../spec/next/kernel-spec.md)
allow the latter reads today, and a claim can change what such a guard sees.

## Case comparison

The [Lean comparisons](../../../proof/Fixtures/WaitRestoration.lean) use the
existing source trees and L12 rows. The fixtures as written use bare `u64`
or `u8` states. The candidate readings give the watched state a declared
`ready` condition, meaning nonzero, and give the unrelated total its own
state type. The declarations and signature obligations are supplied for the
comparison. They are not current source verdicts. The local row checks are
evidence for the comparison, not a derivation of the complete source view.
The first-case state fixture's `firstCaseDerives` stand-in checks integer
constant comparisons. It supplies the counted header's endpoint facts.
`skippedRestoreRefused` checks that an exit with the original duty and no
signature exports fails. The candidate still needs a source derivation
excluding the zero-iteration edge for these bounds.

| Premise | First concurrent case | Relay | Early join |
| --- | --- | --- | --- |
| Guard and creation | The child tests the watched cell for nonzero, and creation at zero puts the duty on the root's cell place. | `consume` tests the watched cell for nonzero, and zero creates a duty on that cell. The total has no declared waiting condition. | The guard and creation are the same as in the first case. |
| Call and start | The observing handle goes to `wait_until_set`. The root retains its duty. | The `run` call row passes a reference to the root's cell, and the new `run` activation binds that reference. The candidate call contract takes the duty there and returns none. The start of `relay` passes observing handles to the child, which forwards them to `consume`. | The root retains the duty through the same start. |
| Restoring or preserving | The unguarded write of 1 establishes the condition. The child starts without a duty and its write of 2 keeps the condition. | `run` writes 7 before joining. `consume` reads the watched state and writes the total, which carries no restoration condition. | The root's restoring atomic statement follows the first use of the bound child result. The root has not restored the condition at that use. |
| Join and exit | The binding joins at the end of the counted body, after restoration. The row that captures `0..1` and its first header step enter the body. A proof that the general source derivation rules out the zero-iteration edge remains open. | The whole-statement start joins at activation exit after the write. The actual reference and restoration give case evidence for the borrowed argument mapping. Its source-level justification is an adapter premise. | The first use generates a source join while the root still owes restoration. The candidate excludes that edge. |

The separate transfer comparison uses relay's two share steps. In the
positive control, the starter owes `ready` on its cell place. A share of
that cell occupies a different place and the start binds its value to the
child's `cell` parameter. Supplying a hypothetical duty on that parameter
checks the local transfer and the removal from the starter. The share of
the total supplies the negative control. The two handles have identical
source types and different object identities. This local check concerns
the start alone. The `relay` comparison in the table uses
the observer signature. The model verifies the same-object fact for these
steps. A general static proof of that fact from the share and the stable
place path is still needed.

## Guards the judgment refuses

A header of `Control.atomicBegin` holds a guard as `words`, the one-word cells
it reads before the statement's point, and a `test`. It has no form for a
call. The row table gives a guard that calls a helper the test `outside`
(`withExpr` returns "a function call outside a call position" for a function
call that is not at a statement), and `rowTest` keeps it. The source rows
never fill `words`, so a one-word read in a source guard reaches the machine
only as a test that reads a place whose root is a word, which `evalTest`
refuses. Each header below runs through three places that can refuse it. The
fixtures in [Fixtures/WaitRestoration.lean](../../../proof/Fixtures/WaitRestoration.lean)
build the headers by hand over a script that creates an object and begins an
atomic statement on it.

| Header | Label `none` | Label `helper` or `word` | Label `condition` |
| --- | --- | --- | --- |
| A test that is a call (`callHeader`) | `unguardedTestRefused`: the test is not `true` outright. | `unadmittedGuardLabelRefused`: the view fails `Passes`. | `callGuardLacksAgreement`: the evaluator errors where the agreement needs a value. |
| A test that reads a word place (`wordTestHeader`) | `unguardedTestRefused`, as above. | `unadmittedGuardLabelRefused`. | `wordTestGuardLacksAgreement`, for the same reason. |
| A header with `words` (`wordsHeader`) | `wordReadingGuardHasNoEdge`: no action matches, whatever its label. | The same theorem. | The same theorem. |

`plainGuardMatches` and `plainGuardEvaluates` check the same shapes without a
call or a word read: the edge matches, the statement begins and the evaluator
returns a value. Each refusal therefore comes from the call or the word read.
A mutated copy of the judgment shows that each refusal depends on its own
premise. The copy drops the `words` conjunct of the row match, the test
conjunct of the unguarded label, the refusal of `helper` and `word` in
`GuardAdmitted`, and the evaluation requirement of the guard premise. The
[proof run on it](https://github.com/Ming-Research/Whitefoot/actions/runs/50516687003)
fails in `wordReadingGuardHasNoEdge`, `unguardedTestRefused`,
`unadmittedGuardLabelRefused` and, through the generic guard-premise lemma,
`callGuardLacksAgreement` and `wordTestGuardLacksAgreement`. The same run
leaves `plainGuardMatches` and the evaluation facts passing. The unmutated
revision passes [the same check](https://github.com/Ming-Research/Whitefoot/actions/runs/50516688523).

What is still open. The headers are written by hand. No source program with a
helper guard has been run through `atomicHeader`, so the claim that the row
table gives such a guard the test `outside` rests on reading `withExpr`.
The `condition` check applies at a reachable state where the strand has begun
the statement, and it refuses only a test the evaluator cannot evaluate at
that state. A call in a branch the state does not take is not refused there.
A source judgment that refuses every helper call and one-word read in a guard
still has to be stated and related to these premises.

## What the existing kernel evidence establishes

- `firstCaseNoStall` excludes `AllWait` for every reachable first-case
  state under each unordered environment. The proof follows the existing
  all-interleavings walk and `firstCaseEnds`.
- `earlyJoin_stalls` gives a reachable `AllWait` witness, and
  `earlyJoin_stops_walk` checks all interleavings of its fixture. The extra
  `earlyJoin_false_guard_check` shows that the child in the witness has a
  false guard and that no strand holds the object at that point.
- `relayWaitingChildMet` proves that one execution reaches a restoring
  step with the child in `consume` above `relay`. For the all-interleavings
  preservation claim the Lean implication `relayWaitingChildKept_of_walk`
  takes a true walk as its premise. The fixture evaluates the walk natively
  and the universal entry remains open in the theorem table. See
  [the relay evidence](FIRST-CASE.md#the-relay-program-what-the-probe-gave).

## Correspondence still to prove

The source agreement links each shared creation's destination to the
handle and state just written for the new object. An atomic exit checks
the identity of the held object through its responsible place. A stable
place keeps both its resolved location and its value. That requirement
applies to a live strand's top frame while another strand or the host
steps, including host production for that strand. It also covers each
queued release step, including any further cleanup it queues, and each
state of an ordinary call while the caller retains a duty. The comparison
`otherStrandCannotRetargetDuty` checks that a child's write to its own
binding cannot make the agreement count the parent's duty on another
object. A state change outside a hold must keep the declared conditions.
A supplied implementation with an unheld change therefore needs
preservation evidence from its shared effects.

Call entry compares the input duties through the actual arguments. On
return the output duties link the callee's places before `.ret` to the
caller places after the results are written. The latter lie under actual
result destinations or keep an existing handle in place. The same
signature applies through a self-tail replacement. Relay returns an
empty duty list. The separate `freshDutyCanMoveAtReturn` fixture follows a
handle first created by the callee into the caller's result binding.
`scopeReleaseIsPending` shows that this binding keeps the handle when the
scope exit queues its release. `releasedPlaceCannotKeepDuty` checks that
the agreement refuses an outstanding duty there when that release runs.
A general source adapter establishing the premises remains open.

`AllWait` uses `Final`, which checks both strand steps and eligible host
steps. The predicate requires an unended machine with a nonempty set of
unfinished strands, each reporting an atomic or join wait. L12 reports the
same atomic wait when a second strand holds the object and when the guard
is false. The agreement requires that holders stay live, and excludes
source waiting operations in holders and overlap members. An overlap
site's entries must have nonwaiting signatures under either execution
choice. A holder or member may still enter the scheduler's joining mode
for an overlap site. The agreement requires its join targets to be members
it started, and all joins to lead to deeper strands. In an `AllWait`
state with a holder, following its overlap joins would have to reach a
member that can neither take a source wait nor join a deeper member.
With holders excluded, the atomic wait in EXEC-8 can be related to the
guard test. A state with only source and overlap joins also has a deepest
waiting strand whose join requires a still deeper one. These arguments
still need to be proved for the candidate statement.

Waiting for a pending host operation is outside `AllWait`, including
when a pipe's peer is another strand of the program. An infinite path on
which a responsible strand keeps computing remains possible under this
candidate.
