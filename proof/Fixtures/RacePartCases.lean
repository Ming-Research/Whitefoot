import Fixtures.RaceParts

/-!
# The statements under race freedom, on executions

Each test of `Fixtures/RaceParts.lean` holds at every step of the scripts
that meet the premises of `ChapterTwelveRaceFree`, and each fails on an
execution that breaks one of them or on a trace that has lost an order.
-/

namespace Probe.RacePartCases

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.MemberSteps Probe.MemberOrigins Probe.RaceParts

/-! ## Executions that meet the premises

`Fixtures/ConcurrencyPremises.lean` and `Fixtures/ConcurrencyCounterexamples.lean`
(`terminatedLocal`) check the premises of those not checked here. -/

-- Sites of two members, taken or in order, and the host's termination.
#guard everyStep allOrdered localWrite {}
#guard everyStep allOrdered localWrite takeAll
#guard everyStep allOrdered localWrite terminatedLocal
#guard everyStep allOrdered reduction {}
#guard everyStep allOrdered reduction takeAll
#guard everyStep allOrdered twoHosts memberOrder
#guard everyStep allOrdered twoHosts { memberOrder with overlap := fun _ _ => true }
#guard everyStep allOrdered hostAccumulate hostsInOrder
#guard everyStep allOrdered hostAccumulate { hostsInOrder with overlap := fun _ _ => true }
#guard everyStep allOrdered nestedAccumulation {}
#guard everyStep allOrdered nestedAccumulation takeAll
#guard everyStep allOrdered siteInStatement {}
#guard everyStep allOrdered siteInStatement takeAll

-- A member that is stuck, beside one that writes.
#guard everyStep allOrdered stuckMember {}
#guard everyStep allOrdered stuckMember takeAll

-- Statements, guards, a start with a binding and a close that gives a state.
#guard everyStep allOrdered consumer {}
#guard everyStep allOrdered (guardOnWord true) {}
#guard everyStep allOrdered closeInStatement {}
#guard everyStep allOrdered bindingJoin {}

-- Either of two members ends the last handle of a frozen object, and one
-- ends a word's.
#guard premisesHold pathJudges memberFrozenSites (frozenMembers true) takeAll
#guard everyStep allOrdered (frozenMembers true) takeAll
#guard premisesHold wordJudges (oneSite two) wordCleanup takeAll
#guard everyStep allOrdered wordCleanup takeAll

-- The steps of `guardTransfer` before the one that keeps no handle of the
-- word its guard reads.
#guard (List.range 5).all fun i =>
  (afterSteps (guardTransfer false) {} (List.replicate i [])).any fun m =>
    rowsStayLocalAt (guardTransfer false) {} m && handlesCountedAt m
#guard (stepsAlong (guardTransfer false) {} (List.replicate 5 [])).any (·.all allOrdered)

/-! ## A handle taken out of a shared object's state -/

#guard localPremisesHold frozenThroughState {}
#guard everyStep allOrdered frozenThroughState {}
-- Every execution ends, with the frozen object's life ended by the context
-- after two reads of its value there.
#guard (explore frozenThroughState {} 80 (Machine.start frozenThroughState)).any fun ms =>
  !ms.isEmpty && ms.all fun m =>
    m.ended.isSome && (m.obj? handedObject).any (fun ob => !ob.live) &&
      (m.trace.toList.filter fun e => e.strand == [0] &&
        e.kind == .access { kind := .read, place := ⟨.frozen handedObject, []⟩ }).length == 2 &&
      m.trace.toList.any fun e => e.strand == [0] &&
        (match e.kind with | .endOfLife o _ => o == handedObject | _ => false)

/-! ## Each test fails where a premise or an order is missing -/

/-- Whether some step of a schedule fails a test. -/
def failsAlong (p : Step Pt → Bool) (c : Script) (env : Env) (sched : List StrandId) : Bool :=
  (stepsAlong c env sched).any (·.any fun s => !p s)

-- Without the starts, no order puts the starter's writes before its members'.
#guard !everyStep (strandsOrdered ∘ without (fun | .start _ => true | _ => false)) localWrite takeAll

-- A context reads another's parameter by its name.
#guard !everyStep activationsOrdered foreignParameter {}
#guard !everyStep bindingsOrdered foreignBinding {}
#guard (machinesOf foreignParameter {}).any fun m => !rowsStayLocalAt foreignParameter {} m

-- Two members write one element of a state.
#guard !everyStep statesOrdered sharedElement takeAll
#guard everyStep statesOrdered sharedElement {}

-- A start copies a handle that no count holds, and the context reads the
-- frozen value while the starter ends the only counted handle.
#guard failsAlong handlesOrdered uncountedStart {} readBeforeEnd
#guard failsAlong frozenWordsOrdered uncountedStart {} readBeforeEnd

-- A guard reads a word between the end of its life and its release. The read
-- is after the end of life, so `HandlesInOrder` says nothing of it; that no
-- use follows an end of life is what the premise on handle sources gives.
#guard [false, true].all fun retry =>
  let sched := atGuardRead retry ++ [[], [0]]
  failsAlong frozenWordsOrdered (guardTransfer retry) {} sched &&
    (stepsAlong (guardTransfer retry) {} sched).any (·.all handlesOrdered)

-- Without the statements' ends, nothing orders the creation of the frozen
-- object or the root's write of the state before what the context does.
#guard !everyStep (handlesOrdered ∘ without (fun | .atomicEnd _ | .atomicEffect _ => true | _ => false))
  frozenThroughState {}
#guard !everyStep (statesOrdered ∘ without (fun | .atomicEnd _ | .atomicEffect _ => true | _ => false))
  frozenThroughState {}

end Probe.RacePartCases
