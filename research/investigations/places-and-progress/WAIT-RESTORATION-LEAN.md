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
place path is still needed. The agreement checks the child's parameter
after binding all arguments. `overwrittenParameterCannotTakeDuty` shows
why membership in the argument list is insufficient. In the L12 probe,
two arguments use the same parameter name and the second handle replaces
the first.

## Guards the judgment refuses

A header of `Control.atomicBegin` has `words` for one-word cell reads
before the statement's point and a `test` to evaluate at that point.
`Test` can read a place, return a Boolean or report `outside`. For a
resolved helper call in a guard, `withExpr` produces `outside` and
`rowTest` preserves it. The source rows leave `words` empty. The
[Lean fixtures](../../../proof/Fixtures/WaitRestoration.lean) construct
the headers below by hand to check the row match, the label and, for
the two unsupported tests, the agreement at a begun atomic statement.

`SourceModelAgreement` reads the presence of `when` from the same source
tree that supplies the execution rows of `Safe4`. The fixture parses an
explicit constant comparison and the form with `when` omitted, then
runs each to its atomic row after creation and checks that both headers
test true. For any reachable row with a written guard,
`sourceWhenWithOutstandingDutyRefused` rules out an edge labelled
`none`. An admitted condition edge requires an empty duty list, so no
passing candidate view can cover this row with a duty still owed there.

| Header | Label `none` | Label `helper` or `word` | Label `condition` |
| --- | --- | --- | --- |
| An `outside` test representing a helper call (`callHeader`) | `unguardedTestRefused`: the test is not `true` outright. | `unadmittedGuardLabelRefused`: the view fails `Passes`. | `callGuardLacksAgreement`: the evaluator errors where the agreement needs a value. |
| A test that reads a word place (`wordTestHeader`) | `unguardedTestRefused`, as above. | `unadmittedGuardLabelRefused`. | `wordTestGuardLacksAgreement`, for the same reason. |
| A header with `words` (`wordsHeader`) | `wordReadingGuardHasNoEdge`: no action matches, whatever its label. | The same theorem. | The same theorem. |

`plainGuardMatches` and `plainGuardEvaluates` use an empty `words` list
and a test that returns true. The edge matches and the begun statement's
test evaluates successfully. The fixture builds with the original judgment
before and after the four mutations below. Each mutation was run separately,
and each build exits 1 with the indicated proof failing in the fixture.
[Mutation run](https://github.com/Ming-Research/Whitefoot/actions/runs/50518738907/job/155879068041)

| Change to the judgment | Proof that fails |
| --- | --- |
| Drop the empty `words` requirement in `Action.Matches`. | `wordReadingGuardHasNoEdge` |
| Drop the requirement that an edge marked `none` tests true outright. | `unguardedTestRefused` |
| Admit `helper` and `word` in `GuardAdmitted`. | `unadmittedGuardLabelRefused` |
| Drop successful test evaluation from the guard agreement. | `guardEvaluationRefused`, used for both tests labelled `condition` |

The helper result covers the hand-written `outside` header. Its connection
to a parsed helper call comes from reading `withExpr` and `rowTest`.
The `condition` check covers evaluation at a reachable state where a strand
has begun the statement. A general source judgment that refuses every helper
call and one-word read in a guard, including in a branch evaluation never
takes, and its correspondence to the L12 premises remain open.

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
handle and state just written for the new object. Every annotated atomic
exit must end a continuous hold of the object named by its responsible
place. Its declared change relates the object's state before acquisition
to its state after the end. `emptyEndCannotDischarge` checks the agreement
against an L12 row that advances through `.atomicEnd` with nothing held.

A stable place keeps both its resolved location and its value. That
requirement covers row accesses made before a waiting guard or host
call advances the active frame. It covers the saved continuation of an
overlap site while its members run in order, including their return to
the continuation. It also covers a live strand's top frame while another
strand or the host steps, each queued release and its further cleanup,
and an ordinary call while the caller retains a duty. The comparison
`otherStrandCannotRetargetDuty` checks that a child's write to its own
binding cannot make the agreement count the parent's duty on another object.
`inOrderMemberCannotRetargetDuty` checks the corresponding write by a
member running on the same strand. A state change outside a hold must keep
the declared conditions.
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

The [restoration premise comparisons](https://github.com/Ming-Research/Whitefoot/actions/runs/50559147565/job/156005460305)
weakened four premises independently. Waiving the hold requirement when
nothing is held, omitting the step into a wait, exempting the steps of
an in-order member on the same strand, and omitting the child's stored
argument each made its corresponding fixture proof fail. The unchanged
fixture built before and after these comparisons.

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
