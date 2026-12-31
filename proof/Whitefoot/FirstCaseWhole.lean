module

public import Whitefoot.FirstCaseProof.FactsClosure
public import Whitefoot.FirstCaseProof.DivisionClosure
public import Whitefoot.FirstCaseProof.Parses
public import Whitefoot.FirstCaseProof.Division
public import Whitefoot.FirstCaseSchedules
public import Whitefoot.FirstCaseSafety
public import Whitefoot.FirstCaseProgress
public import Whitefoot.WaitingChildKept
public import Whitefoot.FirstCasePredicted
public import Whitefoot.FirstCaseDivisionStuck
public import Whitefoot.FirstCaseDivisionWalk

/-!
# The first concurrent case, whole (part L14)

`FirstCaseWhole` conjoins what the model proves of the first concurrent
case, `tests/programs/bound_context_block_end.wf`, and of its two division
variants, each of a code whose source its bytes derive:

- its bytes derive its tree and the judgments the model runs on it reject
  nothing (`FirstCaseAccepted`);
- the two schedules are two executions that no execution passes both of
  (`FirstCaseReachable`);
- every execution is safe (`FirstCaseSafe`), none stops with every strand
  waiting (`FirstCaseNoStall`), every end the host did not make has status 0
  with every life ended before it (`FirstCaseEnds`), and every fair execution
  the host never terminates makes the progress WAIT-2 promises
  (`FirstCaseProgress`);
- while the child waits at its guard, a step of the root context preserves
  the child's record and frame bindings. A write to the shared state makes
  the guard true (`FirstCaseWaitingChildKept`).
- every ready strand and every arrival is covered by the state of its point
  (`FirstCaseFacts`, `FirstCaseArrivalsCovered`), and the states hold what
  the independent prediction says (`FirstCaseStatesAsPredicted`);
- each division variant's bytes derive its tree; without the guard one
  schedule stops at the division and OP-17 rejects it
  (`UnguardedDivisionStuck`, `UnguardedDivisionRefused`); with it the started
  context waits while the state is 0, no execution stops at the division,
  and OP-17 accepts it under a derivation sound there
  (`GuardedDivisionWaitsAtZero`, `GuardedDivisionSafe`,
  `GuardedDivisionDerived`).

The `example`s below show the premises of the statements over executions
are met: a fair execution the host never terminates, a reachable machine
where no source steps that the host did not end, and a machine where the
root context's write meets the started context waiting at its guard.

Left out:
- deadlock in general: the first case rules out only a stop where every
  strand waits;
- the judgments of parts L3, L4, L6 and L13, which the model does not run on
  a source (among them part 3 of #1221);
- that part L9's one derivation derives the guarded variant's obligation,
  and that the theory step finds no state of the variants contradictory
  (`FirstCaseDivisionFacts.lean`);
- normalizing a code whose objects end by more than one walk: the facts
  closures compare machines with every walk the one the code gives.
-/

@[expose] public section


namespace Kernel

/-- What the model proves of the first concurrent case and its division
variants. -/
def FirstCaseWhole : Prop :=
  FirstCaseAccepted ∧ FirstCaseReachable ∧ FirstCaseSafe ∧ FirstCaseNoStall ∧ FirstCaseEnds ∧
    FirstCaseProgress ∧ FirstCaseWaitingChildKept ∧ FirstCaseFacts ∧ FirstCaseArrivalsCovered ∧
    FirstCaseStatesAsPredicted ∧ GuardedDivisionParses ∧ UnguardedDivisionParses ∧
    UnguardedDivisionStuck ∧ GuardedDivisionWaitsAtZero ∧ GuardedDivisionSafe ∧
    GuardedDivisionDerived ∧ UnguardedDivisionRefused

/-- The whole, from the first case's facts and the guarded variant's
judgment. -/
theorem firstCaseWhole_of (hf : FirstCaseFacts) (hg : GuardedDivisionDerived) : FirstCaseWhole :=
  ⟨firstCaseAccepted, firstCaseReachable, firstCaseSafe, firstCaseNoStall, firstCaseEnds,
    firstCaseProgress, firstCaseWaitingChildKept, hf, firstCaseArrivalsCovered_of_facts hf,
    firstCaseStatesAsPredicted, guardedDivisionParses, unguardedDivisionParses,
    unguardedDivisionStuck, guardedDivisionWaitsAtZero, guardedDivisionSafe, hg,
    unguardedDivisionRefused⟩

theorem firstCaseWhole : FirstCaseWhole :=
  firstCaseWhole_of firstCaseFacts_hold guardedDivisionDerived

/-- `FirstCaseProgress` speaks of at least one execution. -/
example : ∃ (ms : Nat → Machine SourcePt) (sched : Nat → StepSource),
    ms 0 = Machine.start firstCaseCode ∧ Fair firstCaseCode firstCaseEnv.unordered ms sched ∧
      ∀ n, (ms n).endedByHost = false :=
  firstCase_fair_exists

/-- `FirstCaseEnds` speaks of at least one machine. -/
example : ∃ m : Machine SourcePt,
    Reaches firstCaseCode firstCaseEnv.unordered (Machine.start firstCaseCode) m ∧
      Final firstCaseCode firstCaseEnv.unordered m ∧ m.endedByHost = false :=
  ⟨firstCaseFairEnd, reaches_firstSteps _ _ 40 _, final_of_ended firstCaseFairEnd_ended,
    (checked_parts _ (firstCaseNode_parts _ (walk_reaches firstCase_walk
      (reaches_firstSteps firstCaseCode firstCaseEnv.unordered 40 (Machine.start firstCaseCode))))).2.2.2⟩

/-- `FirstCaseWaitingChildKept` speaks of at least one step. -/
example : FirstCaseWaitingChildMet := firstCaseWaitingChildMet

end Kernel
