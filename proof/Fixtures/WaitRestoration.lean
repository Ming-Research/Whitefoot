import Whitefoot.WaitRestoration
import Whitefoot.FirstCaseProof.Joins
import Whitefoot.WaitingChildKept
import Fixtures.FirstCaseSafety
import Fixtures.Examples

/-! Local evidence for the proposed wait judgment. The fixtures' source rows
and executions are shared with the existing concurrency proofs. The named
state types and contracts below are candidate annotations. -/

namespace Probe.WaitRestoration

open Kernel Kernel.WaitRestoration

private def ready : ConditionName := ⟨"Watched", "ready"⟩

private def nonzero : Kernel.WaitRestoration.Condition := fun _ v =>
  match v with
  | .int _ _ n => n != 0
  | _ => false

private def conditions : Conditions := fun n => if n = ready then some nonzero else none

private def cell : Place := .binding ([], 0) (binderName "cell" [0])
private def total : Place := .binding ([], 0) (binderName "total" [1])
private def rootDuty : Duty := ⟨cell, ready⟩
private def childCell : Place := .binding ([0], 0) "cell"
private def childDuty : Duty := ⟨childCell, ready⟩

private def setTo (v : Owned) : StateChange := fun _ after => after = v

private theorem creationRecordsDuty (v : Owned) :
    Creation conditions "Watched" cell v [rootDuty] := by
  intro n test _ declared
  by_cases h : n = ready
  · subst n
    exact Or.inr (by simp [rootDuty])
  · simp [conditions, h] at declared

private theorem zeroNeedsDuty (bits : Nat) :
    ¬ Creation conditions "Watched" cell (.int bits false 0) [] := by
  intro h
  rcases h ready nonzero rfl (by simp [conditions]) with keeps | owes
  · have zero := keeps []
    simp [nonzero] at zero
  · simp at owes

private theorem totalCreatesNoDuty :
    Creation conditions "Total" total (.int 8 false 0) [] := by
  intro n test ty declared
  by_cases h : n = ready
  · subst n
    simp [ready] at ty
  · simp [conditions, h] at declared

private theorem restores (v : Owned) (good : nonzero [] v = true) :
    AtomicExit conditions (fun _ => True) "Watched" cell (setTo v) [rootDuty] [] := by
  have goal : Establishes nonzero (setTo v) := by
    intro args a b h
    change b = v at h
    subst b
    simpa [nonzero] using good
  constructor
  · intro n test _ declared
    by_cases h : n = ready
    · subst n
      have e : nonzero = test := by simpa [conditions] using declared
      subst test
      exact Or.inl (fun args a b h _ => goal args a b h)
    · simp [conditions, h] at declared
  · intro d hd
    have e : d = rootDuty := by simpa using hd
    subst d
    exact ⟨trivial, Or.inr ⟨rfl, rfl, nonzero, by simp [conditions, rootDuty], goal⟩⟩

private theorem guardedReader (owning : List Duty) (h : owning = []) :
    GuardEntry conditions "Watched" (.condition ready nonzero) owning :=
  ⟨⟨rfl, by simp [conditions]⟩, h⟩

private theorem childKeepsAfterGuard :
    AtomicExit conditions (fun _ => True) "Watched" childCell (setTo (.int 64 false 2)) [] [] := by
  constructor
  · intro n test _ declared
    by_cases h : n = ready
    · subst n
      have e : nonzero = test := by simpa [conditions] using declared
      subst test
      refine Or.inl ?_
      intro args a b eq _
      change b = .int 64 false 2 at eq
      subst b
      rfl
    · simp [conditions, h] at declared
  · simp

theorem observerStart (args : ValueArguments) :
    Start (fun _ _ => False) (fun _ => True) args [] [rootDuty] [rootDuty] [] := by
  simp [Start]

theorem relayCall : Call (fun _ => True) true [] [rootDuty] [] [rootDuty] [] := by
  simp [Call]

private def machineAfter (c : SourceCodeK) (n : Nat) : Machine SourcePt :=
  firstSteps c firstCaseEnv.unordered n (Machine.start c)

private def controlAt (c : SourceCodeK) (m : Machine SourcePt) (s : StrandId) : Option (Control SourcePt) := do
  let st ← m.strand? s
  let f ← st.frames.head?
  match st.mode, st.pending with
  | .run, [] =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ _ ctl => some ctl
    | .stuck _ => none
  | _, _ => none

private def createsZero (c : SourceCodeK) (n bits : Nat) (atPlace : Place) : Bool :=
  match controlAt c (machineAfter c n) [] with
  | some (.create .shared _ v p _) => p == atPlace && v == .int bits false 0
  | _ => false

private def holdsHandle (m : Machine SourcePt) (p : Place) (o : ObjId) : Bool :=
  m.store.get? p == some (.owned (.handle o))

private def holdsState (m : Machine SourcePt) (o : ObjId) (bits : Nat) (v : Int) : Bool :=
  m.store.get? ⟨.state o, []⟩ == some (.owned (.int bits false v))

private def handleArgument (args : List (String × Held)) (name : String) (o : ObjId) : Bool :=
  ((args.find? fun a => a.1 == name).map Prod.snd) == some (.owned (.handle o))

private def sharesTo (c : SourceCodeK) (n : Nat) (o : ObjId) (dest : Place) : Bool :=
  match controlAt c (machineAfter c n) [] with
  | some (.share actual p _) => actual == o && p == dest
  | _ => false

private def boundJoin (c : SourceCodeK) (m : Machine SourcePt) : Bool :=
  match controlAt c m [] with
  | some (.joinOne dest _) => dest == firstCasePending
  | _ => false

private def joinsEveryChild (c : SourceCodeK) (m : Machine SourcePt) : Bool :=
  match controlAt c m [] with
  | some (.join _) => true
  | _ => false

/-- Both programs initialize the same cell and enter the counted body on the
first header test, before either join. -/
private def entersCountedBody (c : SourceCodeK) : Bool :=
  let before := machineAfter c 2
  let after := machineAfter c 3
  before.store.get? (.binding ([], 0) (binderName "index" [1, 0])) == some (.owned (.int 64 false 0)) &&
    before.store.get? (.binding ([], 0) (binderName "%upper" [1])) == some (.owned (.int 64 false 1)) &&
    (after.strand? []).any fun st => st.frames.head?.any fun f => f.point.pos == [1, 0, 0]

theorem firstCase_rows :
    createsZero firstCaseCode 0 64 cell = true ∧ entersCountedBody firstCaseCode = true ∧
      (match controlAt firstCaseCode (machineAfter firstCaseCode 4) [] with
      | some (.start entry args _ _ _) => entry.fn == "wait_until_set" && handleArgument args "cell" ([], 0)
      | _ => false) = true ∧
      holdsHandle (machineAfter firstCaseCode 9) cell ([], 0) = true ∧
      holdsState (machineAfter firstCaseCode 10) ([], 0) 64 1 = true ∧
      boundJoin firstCaseCode (machineAfter firstCaseCode 10) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem firstCase_obligations :
    Creation conditions "Watched" cell (.int 64 false 0) [rootDuty] ∧
    ¬ Creation conditions "Watched" cell (.int 64 false 0) [] ∧
    GuardEntry conditions "Watched" (.condition ready nonzero) [] ∧
    AtomicExit conditions (fun _ => True) "Watched" childCell (setTo (.int 64 false 2)) [] [] ∧
    AtomicExit conditions (fun _ => True) "Watched" cell (setTo (.int 64 false 1)) [rootDuty] [] ∧ Join [] :=
  ⟨creationRecordsDuty _, zeroNeedsDuty _, guardedReader [] rfl, childKeepsAfterGuard,
    restores _ (by decide), rfl⟩

open FirstCaseProgressProbe in
theorem earlyJoin_rows :
    createsZero earlyJoinCode 0 64 cell = true ∧ entersCountedBody earlyJoinCode = true ∧
      boundJoin earlyJoinCode (machineAfter earlyJoinCode 5) = true ∧
      holdsState (machineAfter earlyJoinCode 5) ([], 0) 64 0 = true ∧
      (machineAfter earlyJoinCode 5).trace.toList.any (isAtomicEffectOf []) = false ∧
      ¬ Join [rootDuty] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by simp [Join]⟩

/-- If the counted body were skipped, the original duty would survive to
the root's exit, which exports no duties. -/
theorem skippedRestoreRefused :
    ¬ Action.Passes conditions (fun _ => True) (fun _ _ => False) [rootDuty] [] (.leave []) := by
  simp [Action.Passes]

/-- The relay's argument is a reference to the root's actual cell, and its
join follows the atomic write on that cell. These are checks of one prefix. -/
theorem relay_rows :
    createsZero relayCode 0 8 cell = true ∧ createsZero relayCode 1 8 total = true ∧
      (match controlAt relayCode (machineAfter relayCode 2) [] with
      | some (.call entry args _ _) => entry.fn == "run" &&
          ((args.find? fun a => a.1 == "cell").map Prod.snd) == some (.ref cell)
      | _ => false) = true ∧
      (machineAfter relayCode 3).store.get? (.binding ([], 1) "cell") = some (.ref cell) ∧
      (match controlAt relayCode (machineAfter relayCode 5) [] with
      | some (.start entry args _ _ _) => entry.fn == "relay" && handleArgument args "cell" ([], 0) &&
          handleArgument args "total" ([], 1)
      | _ => false) = true ∧
      holdsState (machineAfter relayCode 11) ([], 0) 8 7 = true ∧
      joinsEveryChild relayCode (machineAfter relayCode 11) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem relay_obligations :
    Creation conditions "Watched" cell (.int 8 false 0) [rootDuty] ∧
    Creation conditions "Total" total (.int 8 false 0) [] ∧
    GuardEntry conditions "Watched" (.condition ready nonzero) [] ∧
    AtomicExit conditions (fun _ => True) "Total" total (fun _ _ => True) [] [] ∧
    AtomicExit conditions (fun _ => True) "Watched" cell (setTo (.int 8 false 7)) [rootDuty] [] ∧ Join [] := by
  refine ⟨creationRecordsDuty _, totalCreatesNoDuty, guardedReader [] rfl, ?_, restores _ (by decide), rfl⟩
  constructor
  · intro n test ty declared
    by_cases h : n = ready
    · subst n
      simp [ready] at ty
    · simp [conditions, h] at declared
  · simp

private def watchedShare : Place := .binding ([], 1) (binderName "watched" [0])
private def summedShare : Place := .binding ([], 1) (binderName "summed" [1])

private def sameObject (m : Machine SourcePt) (p q : Place) : Bool :=
  match m.store.get? p with
  | some (.owned (.handle o)) => holdsHandle m q o
  | _ => false

theorem relayShares :
    (sharesTo relayCode 3 ([], 0) watchedShare && sharesTo relayCode 4 ([], 1) summedShare) = true := by
  decide +kernel

/-- The §5 1a control uses the relay prefix's two shares and value arguments
with a hypothetical entry duty on the child's `cell` parameter. -/
theorem copiedHandleTransfer :
    watchedShare ≠ rootDuty.place ∧
    Start (fun p q => sameObject (machineAfter relayCode 5) p q = true) (fun _ => True) [(watchedShare, childCell)]
      [(rootDuty, childDuty)] [rootDuty] [] [childDuty] := by
  refine ⟨by decide, List.Perm.refl _, List.Perm.refl _, by simp, ?_⟩
  intro pair hp
  have e : pair = (rootDuty, childDuty) := by simpa using hp
  subst pair
  exact ⟨rfl, watchedShare, by simp [childDuty], by decide +kernel⟩

theorem copiedHandleReachesParameter : holdsHandle (machineAfter relayCode 6) childCell ([], 0) = true := by
  decide +kernel

theorem otherObjectRefused :
    ¬ Start (fun p q => sameObject (machineAfter relayCode 5) p q = true) (fun _ => True) [(summedShare, childCell)]
      [(rootDuty, childDuty)] [rootDuty] [] [childDuty] := by
  intro h
  obtain ⟨_, q, arg, same⟩ := h.2.2.2 (rootDuty, childDuty) (by simp)
  have eq : q = summedShare := by simpa [childDuty] using arg
  subst q
  exact (by decide +kernel : sameObject (machineAfter relayCode 5) rootDuty.place summedShare ≠ true) same

theorem unsupportedGuards :
    ¬ GuardEntry conditions "Watched" .helper [] ∧ ¬ GuardEntry conditions "Watched" .word [] := by
  simp [GuardEntry, GuardAdmitted]

private def waitSignatures : Judgment Bool where
  conditions := conditions
  owing := fun _ => []
  edges := []
  stable := fun _ _ _ => True
  sameObject := fun _ _ _ => False
  callDuties := fun _ _ => ([], [])
  returnDuties := fun _ => []
  mayWaitInternally := id

theorem waitingOverlapRefused :
    ¬ Action.Matches waitSignatures false false .flow (.overlap [(true, [])] [] false) := by
  simp [Action.Matches, waitSignatures]

theorem tailKeepsWaitSignature :
    ¬ Action.Matches waitSignatures false false (.leave []) (.tail true [] []) ∧
    ¬ Action.Matches waitSignatures true true (.leave []) (.tail false [] []) := by
  simp [Action.Matches, waitSignatures]

private def freshResultCode : Probe.Script := ⟨[
  [fun a => .finish (.call (1, 0) [] [.binding a "result"] (0, 1)),
   fun a => .finish (.scopeExit [] [(.binding a "result", Owned.handles)] (0, 2)),
   fun _ => .finish (.ret [.unit])],
  [fun a => .finish (.create .shared Owned.handles (.int 8 false 0) (.binding a "local") (1, 1)),
   fun a => .consume (.binding a "local") fun
     | .owned v => .finish (.ret [v])
     | _ => .outside "expected an owned result"]]⟩

private def returnPrefix (n : Nat) : Machine Probe.Pt :=
  firstSteps freshResultCode firstCaseEnv.unordered n (Machine.start freshResultCode)

private def calleeLocal : Place := .binding ([], 1) "local"
private def callerResult : Place := .binding ([], 0) "result"

/-- The callee creates the object after entry, then moves the handle to the
caller's actual result place. -/
theorem freshDutyCanMoveAtReturn :
    (returnPrefix 1).store.get? calleeLocal = none ∧
    (returnPrefix 2).store.get? calleeLocal = some (.owned (.handle ([], 0))) ∧
    (returnPrefix 3).store.get? calleeLocal = none ∧
    (returnPrefix 3).store.get? callerResult = some (.owned (.handle ([], 0))) := by
  decide +kernel

/-- Enqueuing a scope release advances the frame with the handle still
present. Only the subsequent pending step consumes it. -/
theorem scopeReleaseIsPending :
    (returnPrefix 4).store.get? callerResult = some (.owned (.handle ([], 0))) ∧
    (match (returnPrefix 4).strand? [] with
    | some st => match st.pending with
      | .release p _ :: _ => p == callerResult
      | _ => false
    | none => false) = true ∧
    (returnPrefix 5).store.get? callerResult = none := by
  decide +kernel

private def directPlaces : Interpretation Probe.Pt where
  place := fun _ _ p => p
  stateType := fun _ => some "Watched"
  guardArguments := fun _ _ _ => []

private theorem takesScopeRelease :
    stepAt freshResultCode firstCaseEnv.unordered (returnPrefix 4) (.strand []) = some (returnPrefix 5) := by
  have chosen : firstStepper freshResultCode firstCaseEnv.unordered (returnPrefix 4) = .strand [] := by
    decide +kernel
  have isStep : (stepAt freshResultCode firstCaseEnv.unordered (returnPrefix 4) (.strand [])).isSome = true := by
    decide +kernel
  obtain ⟨next, step⟩ := Option.isSome_iff_exists.mp isStep
  have nextPrefix : returnPrefix 5 = stepFirst freshResultCode firstCaseEnv.unordered (returnPrefix 4) :=
    firstSteps_succ freshResultCode firstCaseEnv.unordered 4 (Machine.start freshResultCode)
  rw [nextPrefix, stepFirst, chosen, step] <;> rfl

theorem releasedPlaceCannotKeepDuty (view : Judgment Probe.Pt)
    (owes : ⟨callerResult, ready⟩ ∈ view.owing (0, 2)) :
    ¬ ModelAgreement freshResultCode view directPlaces := by
  intro agreement
  have pendingAtExit : ((returnPrefix 4).strands.any fun st =>
      !st.pending.isEmpty && st.frames.head?.any (fun f => f.point == (0, 2))) = true := by
    decide +kernel
  obtain ⟨st, member, observed⟩ := List.any_eq_true.mp pendingAtExit
  simp only [Bool.and_eq_true] at observed
  obtain ⟨pending, atExit⟩ := observed
  have hasPending : st.pending ≠ [] := by
    intro empty
    simp [empty] at pending
  cases head : st.frames.head? with
  | none => simp [head] at atExit
  | some f =>
    have point : f.point = (0, 2) := by simpa [head] using atExit
    have atHead : f ∈ st.frames.head? := by rw [head] <;> rfl
    have kept := agreement.pendingStable firstCaseEnv (returnPrefix 4) (returnPrefix 5) (.strand [])
      (reaches_firstSteps freshResultCode firstCaseEnv.unordered 4 (Machine.start freshResultCode))
      takesScopeRelease st member hasPending f atHead ⟨callerResult, ready⟩ (by simpa only [point] using owes)
    have same := kept.2
    change (returnPrefix 4).store.get? callerResult = (returnPrefix 5).store.get? callerResult at same
    rw [scopeReleaseIsPending.1, scopeReleaseIsPending.2.2] at same
    cases same

private def watchedPlace (act : ActId) : Place := .binding act "watched"
private def otherPlace (act : ActId) : Place := .binding act "other"
private def flagPlace (act : ActId) : Place := .binding act "flag"

private def interleavingCode : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (.int 8 false 0) (watchedPlace a) (0, 1)),
   fun a => .finish (.create .shared Owned.handles (.int 8 false 0) (otherPlace a) (0, 2)),
   fun _ => .finish (.start (1, 0) [] none (0, 3)),
   fun _ => .finish (.join (0, 4)),
   fun _ => .finish (.ret [.unit])],
  [fun a => .write (flagPlace a) (.owned .unit) (.finish (.goto (1, 1))),
   fun _ => .finish (.ret [.unit])]]⟩

private def interleavingStart : Machine Probe.Pt :=
  firstSteps interleavingCode firstCaseEnv.unordered 3 (Machine.start interleavingCode)

private def retargetedPlace (store : Store) : Place :=
  if (store.get? (flagPlace ([0], 0))).isSome then otherPlace ([], 0) else watchedPlace ([], 0)

private def retargeting : Interpretation Probe.Pt where
  place := fun store _ p => if p = watchedPlace ([], 0) then retargetedPlace store else p
  stateType := fun _ => some "Watched"
  guardArguments := fun _ _ _ => []

private def interleavingStep : Option (Machine Probe.Pt) :=
  stepAt interleavingCode firstCaseEnv.unordered interleavingStart (.strand [0])

/-- An interpretation that selects the parent's place from a child's local
binding can switch between two objects in one step of that child. -/
private theorem childStepRetargetsPlace :
    interleavingStart.store.get? (retargetedPlace interleavingStart.store) = some (.owned (.handle ([], 0))) ∧
    interleavingStep.map (fun m => m.store.get? (retargetedPlace m.store)) =
      some (some (.owned (.handle ([], 1)))) := by
  decide +kernel

theorem otherStrandCannotRetargetDuty (view : Judgment Probe.Pt)
    (owes : ⟨watchedPlace ([], 0), ready⟩ ∈ view.owing (0, 3)) :
    ¬ ModelAgreement interleavingCode view retargeting := by
  intro agreement
  have isStep : interleavingStep.isSome = true := by decide +kernel
  obtain ⟨after, step⟩ := Option.isSome_iff_exists.mp isStep
  have childMoved : after.store.get? (retargetedPlace after.store) = some (.owned (.handle ([], 1))) := by
    have changed := childStepRetargetsPlace.2
    rw [step] at changed
    exact Option.some.inj changed
  have running : (interleavingStart.strands.any fun st =>
      ((st.id == []) && (st.completed == false)) && st.frames.head?.any (fun f => f.point == (0, 3))) = true := by
    decide +kernel
  obtain ⟨st, member, observed⟩ := List.any_eq_true.mp running
  simp only [Bool.and_eq_true, beq_iff_eq] at observed
  obtain ⟨⟨root, live⟩, inRun⟩ := observed
  have other : StepSource.strand [0] ≠ .strand st.id := by rw [root] <;> decide
  cases head : st.frames.head? with
  | none => simp [head] at inRun
  | some f =>
    have point : f.point = (0, 3) := by simpa [head] using inRun
    have atHead : f ∈ st.frames.head? := by rw [head] <;> rfl
    have kept := agreement.interleavedStable firstCaseEnv interleavingStart after (.strand [0])
      (reaches_firstSteps interleavingCode firstCaseEnv.unordered 3 (Machine.start interleavingCode))
      step st member live other f atHead ⟨watchedPlace ([], 0), ready⟩ (by simpa only [point] using owes)
    have same := kept.2
    change interleavingStart.store.get? (retargetedPlace interleavingStart.store) =
      after.store.get? (retargetedPlace after.store) at same
    rw [childStepRetargetsPlace.1, childMoved] at same
    cases same

#standard_axioms_only Probe.WaitRestoration.firstCase_rows Probe.WaitRestoration.firstCase_obligations
  Probe.WaitRestoration.earlyJoin_rows Probe.WaitRestoration.skippedRestoreRefused
  Probe.WaitRestoration.relay_rows Probe.WaitRestoration.relay_obligations
  Probe.WaitRestoration.observerStart Probe.WaitRestoration.relayCall Probe.WaitRestoration.relayShares
  Probe.WaitRestoration.copiedHandleTransfer Probe.WaitRestoration.copiedHandleReachesParameter
  Probe.WaitRestoration.otherObjectRefused Probe.WaitRestoration.unsupportedGuards
  Probe.WaitRestoration.waitingOverlapRefused Probe.WaitRestoration.tailKeepsWaitSignature
  Probe.WaitRestoration.freshDutyCanMoveAtReturn Probe.WaitRestoration.scopeReleaseIsPending
  Probe.WaitRestoration.releasedPlaceCannotKeepDuty Probe.WaitRestoration.otherStrandCannotRetargetDuty

end Probe.WaitRestoration
