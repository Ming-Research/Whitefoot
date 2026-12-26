import Fixtures.EntryArguments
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
#guard everyStep allHold localWrite {}
#guard everyStep allHold localWrite takeAll
#guard everyStep allHold localWrite terminatedLocal
#guard everyStep allHold reduction {}
#guard everyStep allHold reduction takeAll
#guard everyStep allHold twoHosts memberOrder
#guard everyStep allHold twoHosts { memberOrder with overlap := fun _ _ => true }
#guard everyStep allHold hostAccumulate hostsInOrder
#guard everyStep allHold hostAccumulate { hostsInOrder with overlap := fun _ _ => true }
#guard everyStep allHold nestedAccumulation {}
#guard everyStep allHold nestedAccumulation takeAll
#guard everyStep allHold siteInStatement {}
#guard everyStep allHold siteInStatement takeAll

-- A member that is stuck, beside one that writes.
#guard everyStep allHold stuckMember {}
#guard everyStep allHold stuckMember takeAll

-- Statements, guards, a start with a binding and a close that gives a state.
#guard everyStep allHold consumer {}
#guard everyStep allHold (guardOnWord true) {}
#guard everyStep allHold closeInStatement {}
#guard everyStep allHold bindingJoin {}

-- Either of two members ends the last handle of a frozen object, and one
-- ends a word's.
#guard premisesHold pathJudges memberFrozenSites (frozenMembers true) takeAll
#guard everyStep allHold (frozenMembers true) takeAll
#guard premisesHold wordJudges (oneSite two) wordCleanup takeAll
#guard everyStep allHold wordCleanup takeAll

-- The steps of `guardTransfer` before the one that keeps no handle of the
-- word its guard reads.
#guard (List.range 5).all fun i =>
  (afterSteps (guardTransfer false) {} (List.replicate i [])).any fun m =>
    rowsStayLocalAt (guardTransfer false) {} m && handlesCountedAt m
#guard (stepsAlong (guardTransfer false) {} (List.replicate 5 [])).any (·.all allHold)

/-! ## A handle taken out of a shared object's state -/

#guard localPremisesHold frozenThroughState {}
#guard everyStep allHold frozenThroughState {}
-- Every execution ends, with the frozen object's life ended by the context
-- after two reads of its value there.
#guard (explore frozenThroughState {} 80 (Machine.start frozenThroughState)).any fun ms =>
  !ms.isEmpty && ms.all fun m =>
    m.ended.isSome && (m.obj? handedObject).any (fun ob => !ob.live) &&
      (m.trace.toList.filter fun e => e.strand == [0] &&
        e.kind == .access { kind := .read, place := ⟨.frozen handedObject, []⟩ }).length == 2 &&
      m.trace.toList.any fun e => e.strand == [0] &&
        (match e.kind with | .endOfLife o _ => o == handedObject | _ => false)

/-! ## Other ways a handle travels -/

/-- Whether every execution of a script ends, in at least one end, with every
object's life ended. -/
def endsClean {C : Type} [Code C Pt] (c : C) (env : Env) : Bool :=
  (explore c env 80 (Machine.start c)).any fun ms =>
    !ms.isEmpty && ms.all fun m => m.ended.isSome && m.objects.all fun (_, ob) => !ob.live

#guard localPremisesHold frozenAfterClaim {}
#guard everyStep allHold frozenAfterClaim {}
#guard endsClean frozenAfterClaim {}

#guard localPremisesHold nestedFrozen {}
#guard everyStep allHold nestedFrozen {}
#guard endsClean nestedFrozen {}

-- The same objects, where the entry receives the outer one's handle. No step
-- put that handle where the start holds it, so the statement on creations is
-- about those a step made; the orders hold of the start's all the same.
def brought : Started Script :=
  ⟨broughtNested, broughtStart, OwnFixture.EntryArguments.formed_of_check (by decide +kernel)⟩

#guard localPremisesHold brought {}
#guard everyStep allHold brought {}
#guard !everyStep (creationsSettledFrom 0) brought {}
#guard endsClean brought {}

#guard localPremisesHold handleReturned {}
#guard everyStep allHold handleReturned {}
#guard endsClean handleReturned {}

#guard [{}, takeAll].all fun env => premisesHold pathJudges handleReaders handleReadByMembers env
#guard [{}, takeAll].all (everyStep allHold handleReadByMembers)
#guard endsClean handleReadByMembers takeAll

#guard localPremisesHold handleReadInTurn {}
#guard everyStep allHold handleReadInTurn {}
#guard endsClean handleReadInTurn {}

-- The sets of earlier events that the tests read agree with happens-before.
#guard [handleReturned, nestedFrozen].all fun c => everyStep (fun s =>
  let t := s.after.trace
  (List.range t.size).all fun j => (List.range t.size).all fun i => s.ordered i j == hb t i j) c {}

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
#guard !everyStep (handlesOrdered ∘ without (fun | .atomicEnd _ | .atomicEffect _ _ => true | _ => false))
  frozenThroughState {}
#guard !everyStep (statesOrdered ∘ without (fun | .atomicEnd _ | .atomicEffect _ _ => true | _ => false))
  frozenThroughState {}

-- The same trace has lost the order of the handle's way through the state.
#guard !everyStep (statementUsesOrdered ∘ without (fun | .atomicEnd _ | .atomicEffect _ _ => true | _ => false))
  frozenThroughState {}
#guard !everyStep (creationsSettled ∘ without (fun | .atomicEnd _ | .atomicEffect _ _ => true | _ => false))
  frozenThroughState {}

-- Without the ends alone, a claim still orders the two accesses to the state
-- at some step where nothing orders the frozen read that follows it.
#guard !everyStep (fun s =>
    let s := without (fun | .atomicEnd _ => true | _ => false) s
    !statesOrdered s || statementUsesOrdered s) frozenAfterClaim {}
#guard !everyStep (usesSeen ∘ without (fun | .atomicEnd _ => true | _ => false)) frozenAfterClaim {}

-- The end of a statement's own handle, which follows its completion, is not
-- ordered before the next statement: the statement is about leading uses.
#guard !everyStep everyStatementUseOrdered frozenThroughState {}

-- A context reads a binding of its own that its starter writes by name.
#guard !everyStep bindingUsesOrdered foreignBinding {}

-- A start copies a handle: the step puts one and neither takes nor makes one.
#guard !everyStep handlesMove uncountedStart {}

end Probe.RacePartCases
