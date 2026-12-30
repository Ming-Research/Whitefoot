import Whitefoot.WaitRestoration
import Whitefoot.FirstCaseProof.Joins
import Whitefoot.WaitingChildKept
import Fixtures.FirstCaseSafety
import Fixtures.FirstCase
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
    before.store.get? (.binding ([], 0) (hiddenName "upper" [1])) == some (.owned (.int 64 false 1)) &&
    (after.strand? []).any fun st => st.frames.head?.any fun f => f.point.pos == [1, 0, 0]

theorem firstCase_rows :
    createsZero firstCaseCode 0 64 cell = true ∧ entersCountedBody firstCaseCode = true ∧
      (match controlAt firstCaseCode (machineAfter firstCaseCode 4) [] with
      | some (.start entry args _ _ _) => entry.fn == "wait_until_set" && handleArgument args "cell" ([], 0)
      | _ => false) = true ∧
      holdsHandle (machineAfter firstCaseCode 9) cell ([], 0) = true ∧
      holdsState (machineAfter firstCaseCode 11) ([], 0) 64 1 = true ∧
      boundJoin firstCaseCode (machineAfter firstCaseCode 11) = true :=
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
      holdsState (machineAfter relayCode 12) ([], 0) 8 7 = true ∧
      (match controlAt relayCode (machineAfter relayCode 12) [] with
      | some (.goto next) => next.fn == "run" && next.phase == 14
      | _ => false) = true ∧
      joinsEveryChild relayCode (machineAfter relayCode 13) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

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
    ¬ Action.Matches waitSignatures (fun _ => false) false false .flow (.overlap [(true, [])] [] false) := by
  simp [Action.Matches, waitSignatures]

theorem tailKeepsWaitSignature :
    ¬ Action.Matches waitSignatures (fun _ => false) false false (.leave []) (.tail true [] []) ∧
    ¬ Action.Matches waitSignatures (fun _ => false) true true (.leave []) (.tail false [] []) := by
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
  hasWhen := fun _ => false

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
  hasWhen := fun _ => false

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

/-! Guards the candidate refuses. The row table turns a guard that calls a
helper into a test that is `outside` (`withExpr`: "a function call outside a
call position"), and a guard that reads a one-word cell is either a header with
`words` or a test that reads a place whose root is a word. Each header below
is run through the proposed rows, the guard label of its edge and the
agreement's guard premise. -/

private def callHeader : Atomic :=
  { test := fun _ => .outside "a function call outside a call position" }

private def wordCell : Place := ⟨.word ([], 0), []⟩

private def wordsHeader : Atomic := { words := [wordCell], test := fun _ => .result true }

private def wordTestHeader : Atomic := { test := fun _ => .read wordCell fun _ => .result true }

/-- Without a word read or a call, the same statement is matched. -/
theorem plainGuardMatches (o : ObjId) :
    Action.Matches waitSignatures (fun _ => false) true true (.guard "Watched" .none) (.atomicBegin o {} true) := by
  simp [Action.Matches, ControlMayWait, waitSignatures]

/-- A header that reads a word has no edge, whatever the view. -/
theorem wordReadingGuardHasNoEdge {P : Type} (view : Judgment P) (hasWhen : P → Bool) (a b : P) (o : ObjId)
    (action : Action) :
    ¬ Action.Matches view hasWhen a b action (.atomicBegin o wordsHeader b) := by
  intro matched
  simp [Action.Matches, wordsHeader] at matched

/-- An unguarded edge needs a test that is true outright, which neither a call
nor a read of a word is. -/
theorem unguardedTestRefused {P : Type} (view : Judgment P) (a b : P) (o : ObjId) (ty : String) :
    ¬ Action.Matches view (fun _ => false) a b (.guard ty .none) (.atomicBegin o callHeader b) ∧
    ¬ Action.Matches view (fun _ => false) a b (.guard ty .none) (.atomicBegin o wordTestHeader b) := by
  refine ⟨?_, ?_⟩ <;> intro matched <;>
    obtain ⟨_, _, actionEq, _, noGuard, omitted⟩ := matched.2.2 <;>
    have impossible := (noGuard (omitted rfl)).2 <;> cases impossible

/-- A view that labels any edge as a helper call or a word read fails. -/
theorem unadmittedGuardLabelRefused {P : Type} (view : Judgment P) (entry a b : P) (ty : String)
    (g : Kernel.WaitRestoration.Guard) (unadmitted : g = .helper ∨ g = .word)
    (edge : (a, b, Action.guard ty g) ∈ view.edges) :
    ¬ view.Passes entry := by
  intro passes
  unfold Judgment.Passes at passes
  have step := passes.2 a b _ edge
  rcases unadmitted with rfl | rfl <;> simp [Action.Passes, GuardEntry, GuardAdmitted] at step

private def beginCode (header : ObjId → Atomic) : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (.int 8 false 0) (watchedPlace a) (0, 1)),
   fun a => .read (watchedPlace a) (Probe.handleOf fun o =>
     .finish (.atomicBegin o (header o) (0, 2))),
   fun _ => .finish (.ret [.unit])]]⟩

private def beginStart (header : ObjId → Atomic) : Machine Probe.Pt :=
  firstSteps (beginCode header) firstCaseEnv.unordered 2 (Machine.start (beginCode header))

private def failedEval {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def beginsAt : Mode Probe.Pt → Bool
  | .atomic _ _ [] next => next == (0, 2)
  | _ => false

private def failsAt (m : Machine Probe.Pt) : Mode Probe.Pt → Bool
  | .atomic o h [] next => next == (0, 2) && failedEval (evalTest (h.held o) (h.test []) m.store [])
  | _ => false

/-- The root strand has begun the statement at point `(0, 1)`. -/
private def begun (header : ObjId → Atomic) : Bool :=
  (beginStart header).strands.any fun st =>
    st.id == [] && st.frames.head?.any (fun f => f.point == (0, 1)) && beginsAt st.mode

/-- The root strand has begun the statement and the machine's evaluator
cannot evaluate its guard's test on the stored state. -/
private def guardFailsToEvaluate (header : ObjId → Atomic) : Bool :=
  (beginStart header).strands.any fun st =>
    st.id == [] && st.frames.head?.any (fun f => f.point == (0, 1)) &&
      failsAt (beginStart header) st.mode

theorem callGuardFailsToEvaluate : guardFailsToEvaluate (fun _ => callHeader) = true := by
  decide +kernel

theorem wordTestFailsToEvaluate : guardFailsToEvaluate (fun _ => wordTestHeader) = true := by
  decide +kernel

/-- A guard with no call and no word read begins and evaluates. -/
theorem plainGuardEvaluates :
    begun (fun _ => ({} : Atomic)) = true ∧ guardFailsToEvaluate (fun _ => ({} : Atomic)) = false := by
  decide +kernel

private theorem guardEvaluationRefused (header : ObjId → Atomic) (view : Judgment Probe.Pt)
    (meaning : Interpretation Probe.Pt) (fails : guardFailsToEvaluate header = true)
    (n : Kernel.WaitRestoration.ConditionName) (test : Kernel.WaitRestoration.Condition)
    (edge : ((0, 1), (0, 2), Action.guard n.stateType (.condition n test)) ∈ view.edges) :
    ¬ ModelAgreement (beginCode header) view meaning := by
  intro agreement
  obtain ⟨st, member, observed⟩ := List.any_eq_true.mp fails
  simp only [Bool.and_eq_true, beq_iff_eq] at observed
  obtain ⟨⟨root, inFrame⟩, failed⟩ := observed
  cases hm : st.mode with
  | run => simp [failsAt, hm] at failed
  | joining ids cells next => simp [failsAt, hm] at failed
  | host call dest writes next produced => simp [failsAt, hm] at failed
  | atomic o h seen next =>
    cases seen with
    | cons x xs => simp [failsAt, hm] at failed
    | nil =>
      simp only [failsAt, hm, Bool.and_eq_true, beq_iff_eq] at failed
      obtain ⟨nextEq, bad⟩ := failed
      cases head : st.frames.head? with
      | none => simp [head] at inFrame
      | some f =>
        have point : f.point = (0, 1) := by simpa [head] using inFrame
        have atHead : f ∈ st.frames.head? := by rw [head] <;> rfl
        have good := agreement.guards firstCaseEnv (beginStart header)
          (reaches_firstSteps (beginCode header) firstCaseEnv.unordered 2
            (Machine.start (beginCode header)))
          st member f atHead o h next hm n.stateType n test (by rw [point, nextEq]; exact edge)
        obtain ⟨_, v, reads, _, evaluated⟩ := good
        rw [evaluated] at bad
        simp [failedEval] at bad

/-- A guard that calls a helper, labelled as a condition, has no agreement. -/
theorem callGuardLacksAgreement (view : Judgment Probe.Pt) (meaning : Interpretation Probe.Pt)
    (n : Kernel.WaitRestoration.ConditionName) (test : Kernel.WaitRestoration.Condition)
    (edge : ((0, 1), (0, 2), Action.guard n.stateType (.condition n test)) ∈ view.edges) :
    ¬ ModelAgreement (beginCode fun _ => callHeader) view meaning :=
  guardEvaluationRefused _ view meaning callGuardFailsToEvaluate n test edge

/-- So has a guard whose test reads a one-word cell at the point. -/
theorem wordTestGuardLacksAgreement (view : Judgment Probe.Pt) (meaning : Interpretation Probe.Pt)
    (n : Kernel.WaitRestoration.ConditionName) (test : Kernel.WaitRestoration.Condition)
    (edge : ((0, 1), (0, 2), Action.guard n.stateType (.condition n test)) ∈ view.edges) :
    ¬ ModelAgreement (beginCode fun _ => wordTestHeader) view meaning :=
  guardEvaluationRefused _ view meaning wordTestFailsToEvaluate n test edge

private def scriptAfter (c : Probe.Script) (n : Nat) : Machine Probe.Pt :=
  firstSteps c firstCaseEnv.unordered n (Machine.start c)

private theorem scriptStep (c : Probe.Script) (n : Nat)
    (chosen : firstStepper c firstCaseEnv.unordered (scriptAfter c n) = .strand [])
    (takes : (stepBy c firstCaseEnv.unordered (scriptAfter c n) []).isSome = true) :
    stepBy c firstCaseEnv.unordered (scriptAfter c n) [] = some (scriptAfter c (n + 1)) := by
  obtain ⟨next, step⟩ := Option.isSome_iff_exists.mp takes
  have nextPrefix : scriptAfter c (n + 1) = stepFirst c firstCaseEnv.unordered (scriptAfter c n) :=
    firstSteps_succ c firstCaseEnv.unordered n (Machine.start c)
  rw [nextPrefix, stepFirst, chosen, stepAt, step] <;> rfl

private def emptyEndCode : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (watchedPlace a) (0, 1)),
   fun _ => .finish (.atomicEnd (0, 2)),
   fun _ => .finish (.ret [.unit])]]⟩

theorem emptyEndAdvancesWithoutRestoring :
    ((scriptAfter emptyEndCode 1).strand? []).any (fun st => st.holding.isEmpty) = true ∧
    ((scriptAfter emptyEndCode 2).strand? []).any
      (fun st => st.frames.head?.any fun f => f.point == (0, 2)) = true ∧
    stateValue (scriptAfter emptyEndCode 2) ([], 0) = some (Probe.u8 0) := by
  decide +kernel

/-- The edge claims to restore the condition, but the row ends no hold. -/
theorem emptyEndCannotDischarge (view : Judgment Probe.Pt)
    (edge : ((0, 1), (0, 2), Action.atomicExit "Watched" (watchedPlace ([], 0))
      (setTo (Probe.u8 1))) ∈ view.edges) :
    ¬ ModelAgreement emptyEndCode view directPlaces := by
  intro agreement
  let held := scriptAfter emptyEndCode 1
  let f : Frame Probe.Pt := { point := (0, 1), act := ([], 0), origin := [] }
  let st := (held.strand? []).getD { id := [], frames := [] }
  have lookup : held.strand? [] = some st := by rfl
  have exit := agreement.atomicExits firstCaseEnv held (scriptAfter emptyEndCode 2) []
    (reaches_firstSteps emptyEndCode firstCaseEnv.unordered 1 (Machine.start emptyEndCode))
    (scriptStep emptyEndCode 1 (by decide +kernel) (by decide +kernel))
    f (0, 2) (by exact ⟨st, held.store, [], lookup, rfl, rfl, rfl, rfl⟩)
    "Watched" (watchedPlace ([], 0)) (setTo (Probe.u8 1)) edge
  obtain ⟨o, _, _, _, _, _, _, _, _, _, ⟨holder, atStrand, holds⟩, _⟩ := exit
  rw [lookup] at atStrand
  cases atStrand
  have nothing : st.holding = [] := by decide +kernel
  simp [nothing] at holds

private def consumesBeforeWait (atomic : Bool) : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (watchedPlace a) (0, 1)),
   fun a => .consume (watchedPlace a) (Probe.handleOf fun o =>
     .finish (if atomic then .atomicBegin o {} (0, 2) else
       .host "clock" [] true (.binding a "got") [] (0, 2))),
   fun _ => .finish (.ret [.unit])]]⟩

/-- After the entry of its wait, the frame of an atomic statement is still at
the statement's row, and the frame of a waiting host call at the point the
call resumes at. -/
private def waitingAfterEntry (c : Probe.Script) (atomic : Bool) : Bool :=
  ((scriptAfter c 2).strand? []).any fun st =>
    st.frames.head?.any (fun f => f.point == (if atomic then (0, 1) else (0, 2))) &&
      match st.mode with
      | .atomic .. => atomic
      | .host .. => !atomic
      | _ => false

theorem waitEntryConsumesBeforeAdvancing :
    (∀ atomic, waitingAfterEntry (consumesBeforeWait atomic) atomic = true ∧
      (scriptAfter (consumesBeforeWait atomic) 2).store.get? (watchedPlace ([], 0)) = none) := by
  intro atomic
  cases atomic <;> decide +kernel

private def rootLocation (m : Machine Probe.Pt) : Option (ActId × Probe.Pt) := do
  let st ← m.strand? []
  let f ← st.frames.head?
  some (f.act, f.point)

private theorem frameAtRootLocation (m : Machine Probe.Pt) (act : ActId) (pt : Probe.Pt)
    (seen : rootLocation m = some (act, pt)) :
    ∃ st f, m.strand? [] = some st ∧ st.frames.head? = some f ∧ f.act = act ∧ f.point = pt := by
  cases root : m.strand? [] with
  | none => simp [rootLocation, root] at seen
  | some st =>
    cases head : st.frames.head? with
    | none => simp [rootLocation, root, head] at seen
    | some f =>
      have location : (f.act, f.point) = (act, pt) := by
        simpa [rootLocation, root, head] using seen
      exact ⟨st, f, by simp, head, congrArg Prod.fst location, congrArg Prod.snd location⟩

/-- A begin's row that consumes the place of a duty its point owes: the frame
stays at that point, so the paused step loses the duty's place. -/
theorem waitEntryCannotDropDuty (view : Judgment Probe.Pt)
    (owes : ⟨watchedPlace ([], 0), ready⟩ ∈ view.owing (0, 1)) :
    ¬ ModelAgreement (consumesBeforeWait true) view directPlaces := by
  intro agreement
  have refuse (atomic : Bool) (agreement : ModelAgreement (consumesBeforeWait atomic) view directPlaces)
      (takes : stepBy (consumesBeforeWait atomic) firstCaseEnv.unordered
        (scriptAfter (consumesBeforeWait atomic) 1) [] = some (scriptAfter (consumesBeforeWait atomic) 2))
      (atStart : rootLocation (scriptAfter (consumesBeforeWait atomic) 1) = some (([], 0), (0, 1)))
      (atWait : rootLocation (scriptAfter (consumesBeforeWait atomic) 2) = some (([], 0), (0, 1)))
      (was : (scriptAfter (consumesBeforeWait atomic) 1).store.get? (watchedPlace ([], 0)) =
        some (.owned (.handle ([], 0)))) : False := by
    let before := scriptAfter (consumesBeforeWait atomic) 1
    let after := scriptAfter (consumesBeforeWait atomic) 2
    obtain ⟨st, f, lookup, head, act, point⟩ := frameAtRootLocation before _ _ atStart
    obtain ⟨st', f', lookup', head', act', point'⟩ := frameAtRootLocation after _ _ atWait
    have same := (agreement.pausedStable firstCaseEnv before after []
      (reaches_firstSteps (consumesBeforeWait atomic) firstCaseEnv.unordered 1
        (Machine.start (consumesBeforeWait atomic))) takes st f st' f' lookup head lookup' head'
      (act'.trans act.symm) (point'.trans point.symm) ⟨watchedPlace ([], 0), ready⟩
      (by simpa only [point] using owes)).2
    change before.store.get? (watchedPlace ([], 0)) = after.store.get? (watchedPlace ([], 0)) at same
    rw [was, (waitEntryConsumesBeforeAdvancing atomic).2] at same
    cases same
  exact refuse _ agreement (scriptStep _ 1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The point a row's waiting host call resumes at. -/
private def waitResumesAt : RowResult Probe.Pt → Option Probe.Pt
  | .ok _ _ (.host _ _ true _ _ next) => some next
  | _ => none

/-- A judgment of `consumesBeforeWait false` that records the created duty at
the call, carries it along the call's edge and returns with it. -/
private def carriedDuty : Judgment Probe.Pt where
  conditions := conditions
  owing := fun pt => if pt = (0, 1) ∨ pt = (0, 2) then [⟨watchedPlace ([], 0), ready⟩] else []
  edges := [((0, 0), (0, 1), .create "Watched" (watchedPlace ([], 0)) (Probe.u8 0)),
    ((0, 1), (0, 2), .flow),
    ((0, 2), (0, 3), .leave [⟨watchedPlace ([], 0), ready⟩])]
  stable := fun _ _ _ => True
  sameObject := fun _ _ _ => False
  callDuties := fun _ _ => ([], [])
  returnDuties := fun _ => [⟨watchedPlace ([], 0), ready⟩]
  mayWaitInternally := fun _ => true

/-- The premises of `hostWaitEntryCannotDropDuty` hold together of
`carriedDuty`, so what it refuses there is the agreement with the machine. -/
theorem carriedDutyPasses :
    carriedDuty.Passes (0, 0) ∧ ⟨watchedPlace ([], 0), ready⟩ ∈ carriedDuty.owing (0, 1) := by
  refine ⟨⟨by simp [carriedDuty], ?_⟩, by simp [carriedDuty]⟩
  intro a b action edge
  simp only [carriedDuty, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
  rcases edge with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨by simp [Kernel.WaitRestoration.Carries, carriedDuty], ?_⟩
    intro n test _ declared
    by_cases h : n = ready
    · subst n
      exact Or.inr (by simp [carriedDuty])
    · simp [carriedDuty, conditions, h] at declared
  · simp [Action.Passes, Kernel.WaitRestoration.Carries, carriedDuty]
  · simp [Action.Passes, carriedDuty]

/-- A waiting host call's row that consumes the place of a duty its point
owes: the step goes on along the call's edge, which carries the duty and so
keeps its place. The frame already stands at the resume point when the call
waits, so only a judgment that passes relates the duty to that point; `Safe4`
is stated of such judgments only. -/
theorem hostWaitEntryCannotDropDuty (view : Judgment Probe.Pt)
    (owes : ⟨watchedPlace ([], 0), ready⟩ ∈ view.owing (0, 1)) :
    ¬ (view.Passes (0, 0) ∧ ModelAgreement (consumesBeforeWait false) view directPlaces) := by
  rintro ⟨passes, agreement⟩
  let before := scriptAfter (consumesBeforeWait false) 1
  let after := scriptAfter (consumesBeforeWait false) 2
  have takes := scriptStep (consumesBeforeWait false) 1 (by decide +kernel) (by decide +kernel)
  have reached := reaches_firstSteps (consumesBeforeWait false) firstCaseEnv.unordered 1
    (Machine.start (consumesBeforeWait false))
  let f : Frame Probe.Pt := { point := (0, 1), act := ([], 0), origin := [] }
  let st := (before.strand? []).getD { id := [], frames := [] }
  have lookup : before.strand? [] = some st := by rfl
  obtain ⟨st', f', lookup', head', act', point'⟩ :=
    frameAtRootLocation after ([], 0) (0, 2) (by decide +kernel)
  have resumes : waitResumesAt
      (execRow st.reach (Code.rowAt (consumesBeforeWait false) f.point f.act) before.store []) =
        some (0, 2) := by decide +kernel
  obtain ⟨store, events, name, args, dest, writes, ran⟩ : ∃ store events name args dest writes,
      execRow st.reach (Code.rowAt (consumesBeforeWait false) f.point f.act) before.store [] =
        .ok store events (.host name args true dest writes (0, 2)) := by
    generalize execRow st.reach (Code.rowAt (consumesBeforeWait false) f.point f.act) before.store [] =
      result at resumes
    unfold waitResumesAt at resumes
    split at resumes
    · cases resumes
      exact ⟨_, _, _, _, _, _, rfl⟩
    · cases resumes
  obtain ⟨b, action, edge, matched⟩ := agreement.rows firstCaseEnv before reached st
    (List.mem_of_find?_eq_some lookup) rfl rfl rfl f rfl store events _ ran
  have next : b = (0, 2) := matched.2.1.1
  have flow : action = .flow := matched.2.2
  subst next flow
  have carries : Kernel.WaitRestoration.Carries (view.stable (0, 1) (0, 2)) (view.owing (0, 1)) (view.owing (0, 2)) :=
    passes.2 _ _ _ edge
  have member : f' ∈ st'.frames := by
    cases frames : st'.frames with
    | nil => rw [frames] at head'; cases head'
    | cons g gs =>
      rw [frames] at head'
      cases head'
      exact List.mem_cons_self
  have same := (agreement.stable firstCaseEnv before after [] reached takes st f lookup rfl
    (0, 2) .flow edge st' f' lookup' member act' point' _ (carries _ owes).2).2
  change before.store.get? (watchedPlace ([], 0)) = after.store.get? (watchedPlace ([], 0)) at same
  have was : before.store.get? (watchedPlace ([], 0)) = some (.owned (.handle ([], 0))) := by
    decide +kernel
  rw [was, (waitEntryConsumesBeforeAdvancing false).2] at same
  cases same

private def inOrderCode : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (watchedPlace a) (0, 1)),
   fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (otherPlace a) (0, 2)),
   fun _ => .finish (.overlap [((1, 0), [])] [] (0, 3)),
   fun _ => .finish (.ret [.unit])],
  [fun a => .write (flagPlace a) (.owned .unit) (.finish (.goto (1, 1))),
   fun _ => .finish (.ret [])]]⟩

private def receiverBelowMember (m : Machine Probe.Pt) : Bool :=
  (m.strand? []).any fun st =>
    match st.frames with
    | member :: owner :: _ => member.origin == [0] && owner.point == (0, 3) && owner.act == ([], 0)
    | _ => false

theorem inOrderMemberStepRetargetsPlace :
    receiverBelowMember (scriptAfter inOrderCode 3) = true ∧
    (scriptAfter inOrderCode 3).store.get? (retargetedPlace (scriptAfter inOrderCode 3).store) =
      some (.owned (.handle ([], 0))) ∧
    (scriptAfter inOrderCode 4).store.get? (retargetedPlace (scriptAfter inOrderCode 4).store) =
      some (.owned (.handle ([], 1))) := by
  decide +kernel

theorem inOrderMemberCannotRetargetDuty (view : Judgment Probe.Pt)
    (owes : ⟨watchedPlace ([], 0), ready⟩ ∈ view.owing (0, 3)) :
    ¬ ModelAgreement inOrderCode view retargeting := by
  intro agreement
  let before := scriptAfter inOrderCode 3
  let after := scriptAfter inOrderCode 4
  let caller : Frame Probe.Pt := { point := (0, 3), act := ([], 0), origin := [] }
  let member : Frame Probe.Pt := { point := (1, 0), act := ([0], 0), origin := [0] }
  let st := (before.strand? []).getD { id := [], frames := [] }
  have present : st ∈ before.strands := List.mem_cons_self
  have under : inOrderMemberAbove before st caller :=
    ⟨[], member, [], { origin := [], site := 0, index := 0, taken := false }, rfl, rfl, rfl, rfl⟩
  have same := (agreement.inOrderStable firstCaseEnv before after (.strand [])
    (reaches_firstSteps inOrderCode firstCaseEnv.unordered 3 (Machine.start inOrderCode))
    (scriptStep inOrderCode 3 (by decide +kernel) (by decide +kernel)) st present caller under
    ⟨watchedPlace ([], 0), ready⟩ owes).2
  change before.store.get? (retargetedPlace before.store) = after.store.get? (retargetedPlace after.store) at same
  rw [inOrderMemberStepRetargetsPlace.2.1, inOrderMemberStepRetargetsPlace.2.2] at same
  cases same

private def startArgs (a b : ObjId) : List (String × Held) :=
  [("cell", .owned (.handle a)), ("cell", .owned (.handle b))]

private def duplicateStartCode : Probe.Script := ⟨[
  [fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (watchedPlace a) (0, 1)),
   fun a => .finish (.create .shared Owned.handles (Probe.u8 0) (otherPlace a) (0, 2)),
   fun a => .read (watchedPlace a) (Probe.handleOf fun o =>
     .read (otherPlace a) (Probe.handleOf fun p =>
       .finish (.start (1, 0) (startArgs o p) none (0, 3) none))),
   fun _ => .finish (.join (0, 4)),
   fun _ => .finish (.ret [.unit])],
  [fun _ => .finish (.ret [])]]⟩

theorem laterArgumentOverwritesEarlier :
    ("cell", .owned (.handle ([], 0))) ∈ startArgs ([], 0) ([], 1) ∧
    (scriptAfter duplicateStartCode 3).store.get? childCell = some (.owned (.handle ([], 1))) := by
  decide +kernel

theorem overwrittenParameterCannotTakeDuty :
    ¬ StartedArgument directPlaces (scriptAfter duplicateStartCode 2).store
      (scriptAfter duplicateStartCode 3).store ([], 0) ([0], 0)
      (startArgs ([], 0) ([], 1)) (watchedPlace ([], 0), childCell) := by
  rintro ⟨o, _, actual, _, _, received⟩
  change (scriptAfter duplicateStartCode 2).store.get? (watchedPlace ([], 0)) =
    some (.owned (.handle o)) at actual
  have was : (scriptAfter duplicateStartCode 2).store.get? (watchedPlace ([], 0)) =
    some (.owned (.handle ([], 0))) := by decide +kernel
  rw [was] at actual
  cases actual
  change (scriptAfter duplicateStartCode 3).store.get? childCell = some (.owned (.handle ([], 0))) at received
  rw [laterArgumentOverwritesEarlier.2] at received
  cases received

private def guardSource (whenClause : String) : Option Source :=
  FirstCaseProbe.sourceOf (String.intercalate "\n" [
    "fn main() -> result: unit pure waits {",
    "  let cell = shared_new::<u8>(value: 0_u8);",
    "  atomic value = &cell" ++ whenClause ++ " {",
    "    set value^ = 1_u8;",
    "  }",
    "  return unit;",
    "}", ""])

private def guardPoint : SourcePt := FirstCaseProbe.sp "main" [1]

private def constantTrueRow (src : Source) : Bool :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  let m := machineAfter c 1
  ((m.strand? []).any fun st => st.frames.head?.any fun f => f.point == guardPoint) &&
    match controlAt c m [] with
    | some (.atomicBegin _ header _) =>
      match header.test [] with
      | .result true => true
      | _ => false
    | _ => false

#guard (guardSource " when 0_u8 == 0_u8").map (fun src => (sourceHasWhen src guardPoint, constantTrueRow src)) ==
  some (true, true)
#guard (guardSource "").map (fun src => (sourceHasWhen src guardPoint, constantTrueRow src)) == some (false, true)

/-- Explicit `when true` must take the candidate guard path. -/
theorem trueWhenCannotMatchAsUnguarded (o : ObjId) :
    ¬ Action.Matches waitSignatures (fun _ => true) true true (.guard "Watched" .none) (.atomicBegin o {} true) := by
  simp [Action.Matches, ControlMayWait, waitSignatures]

theorem trueWhenWithOutstandingDutyRefused :
    ¬ GuardEntry conditions "Watched" (.condition ready nonzero) [rootDuty] := by
  simp [GuardEntry]

/-- Coverage and the passing judgment require the duties to be empty at
every reached source row that begins an atomic statement with a `when`. -/
theorem sourceWhenWithOutstandingDutyRefused (c : SourceCodeK) (view : Judgment SourcePt)
    (meaning : Interpretation SourcePt) (env : Env) (m : Machine SourcePt)
    (reached : Reaches c env.unordered (Machine.start c) m)
    (st : Strand SourcePt) (member : st ∈ m.strands) (live : st.completed = false)
    (pending : st.pending = []) (mode : st.mode = .run)
    (f : Frame SourcePt) (atHead : f ∈ st.frames.head?)
    (written : sourceHasWhen c.source f.point = true) (owes : view.owing f.point ≠ [])
    (store : Store) (events : List RowEvent) (o : ObjId) (header : Atomic) (next : SourcePt)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.atomicBegin o header next)) :
    ¬ (view.Passes (Code.entry c) ∧ SourceModelAgreement c view meaning) := by
  rintro ⟨passes, agreement⟩
  unfold SourceModelAgreement at agreement
  obtain ⟨b, action, edge, matched⟩ := agreement.rows env m reached
    st member live pending mode f atHead store events (.atomicBegin o header next) ran
  obtain ⟨ty, g, rfl, _, unguarded, _⟩ := matched.2.2
  have admitted := (passes.2 f.point b _ edge).2
  cases g with
  | none =>
    have omitted : sourceHasWhen c.source f.point = false := (unguarded rfl).1
    exact Bool.noConfusion (written.symm.trans omitted)
  | condition _ _ => exact owes admitted.2
  | helper => exact admitted.1
  | word => exact admitted.1

end Probe.WaitRestoration
