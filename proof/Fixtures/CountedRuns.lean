import Whitefoot.FirstCaseRealizes
import Whitefoot.FirstCaseProbe
import Whitefoot.OwnProofs.CountedRuns

/-!
# The joint count takes no liveness premise

`reached_of_realizes` is applied from the realization, the answers, the
constants, the four facts of the rows, that the host's values hold no handle,
which functions wait, the literals and the fit of the states' contents alone:
nothing says beforehand that the objects atomic statements hold live, that a
strand that begins one holds nothing, or that a begin names its object at the
type it was created with. Applied to the first case, it leaves the four facts
of the rows (#1225) and the one of the host's values: the walk and the program
give the rest.
-/

namespace OwnFixture

open Kernel

/-- Restrict the proof's map without changing the code the machine runs. -/
private def throughNode (last : Nat) : Realized SourceCodeK SourcePt String :=
  { firstCaseRun firstCaseEnv with
    nodeOf := { node := fun p => (firstCaseNodeOf p).filter fun n => n.1 == 0 && n.2 <= last } }

private abbrev entryOnly := throughNode 0
private abbrev creation := throughNode 1

private def nextFrame (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => m.ended.isNone && (entryOnly.nodeOf f.point).isNone
    | _, _, _ => false

example : ¬ RealizesProgram entryOnly.code entryOnly.env entryOnly.tc entryOnly.pr entryOnly.prog
    entryOnly.nodeOf entryOnly.val := by
  intro real
  have runs : (stepBy entryOnly.code entryOnly.env (Machine.start entryOnly.code) []).any nextFrame = true := by
    decide +kernel
  cases step : stepBy entryOnly.code entryOnly.env (Machine.start entryOnly.code) [] with
  | none => rw [step] at runs; cases runs
  | some m =>
    rw [step] at runs
    change nextFrame m = true at runs
    unfold nextFrame at runs
    split at runs
    · cases runs
    · rename_i st found
      split at runs
      · rename_i f rest pending mode stack
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at runs
        obtain ⟨live, missing⟩ := runs
        have running : RunningFrame entryOnly.code entryOnly.env m [] st f :=
          ⟨Reaches.tail (s := .strand []) (.refl _) step, live, found, pending, mode, rest, stack⟩
        obtain ⟨_, _, here, _⟩ := realizes_at real running
        rw [missing] at here
        cases here
      · cases runs

private theorem entryChecks (last : Nat) : (throughNode last).EntryChecks := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_,
    FirstCaseBody.main, rfl, by decide⟩
  · exact (show accepted firstCaseCells firstCaseNoFacts firstCaseBodies = true by decide +kernel)
  · exact (show programFormed firstCaseCells firstCaseNoFacts firstCaseBodies = true by decide +kernel)
  · exact (show namesFormed firstCaseBodies = true by decide +kernel)
  · change (some (0, 0) : Option (Nat × Nat)).filter (fun n => n.1 == 0 && n.2 <= last) = _
    simp
  · exact EntryRealized.empty (c := firstCaseCode) (prog := firstCaseBodies) (tc := firstCaseCells)
      (nodeOf := (throughNode last).nodeOf) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)

example : entryOnly.AgreedRun (Machine.start entryOnly.code) := (entryChecks 0).initial

private def afterCreation : Machine SourcePt :=
  (stepBy firstCaseCode firstCaseEnv (Machine.start firstCaseCode) []).getD (Machine.start firstCaseCode)

private def rowAtRoot (nodes : NodeMap SourcePt String) (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      frameRealizedB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts nodes firstCaseValues
        firstCaseIns m st f
    | _, _, _ => false

-- The preheader itself is mapped. Restoring its successor makes its row realize again.
example : rowAtRoot creation.nodeOf (Machine.start firstCaseCode) = true ∧
    rowAtRoot creation.nodeOf afterCreation = false ∧
    rowAtRoot (throughNode 2).nodeOf afterCreation = true := by
  decide +kernel

example : creation.AgreedRun afterCreation := by
  apply allAgree_of_agreeing returnAgrees

private def beforeBegin := firstCaseAfter 5 (Machine.start firstCaseCode)

example : ((beforeBegin.strand? []).bind (beginCapture firstCaseCode beforeBegin)).isSome = true := by
  decide +kernel

example : (firstCaseRun firstCaseEnv).AgreedRun beforeBegin := by
  apply allAgree_of_agreeing returnAgrees

example {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StatementObjectsLive (P := P) R.code R.env ∧
      ∀ m, Reaches R.code R.env (Machine.start R.code) m → BeginsUnheld R m ∧ R.Reached m ∧ HandlesCountedIn m :=
  ⟨statementObjectsLive_of_realizes real holds constants keeps bare exits starts waiting contents rows plain,
    fun m reach =>
    have all := reached_of_realizes real holds constants keeps bare exits starts waiting contents rows plain m reach
    ⟨all.2.1, all.1, all.2.2.2⟩⟩

/-- Both functions of the first case wait. -/
theorem firstCase_waits : WaitsFormed (fun _ => true) firstCaseBodies := by
  decide +kernel

/-- No literal of the first case holds a handle. -/
theorem firstCase_literals : literalsWithoutHandles firstCaseBodies = true := by
  decide +kernel

/-- In the first case a strand that begins a statement holds nothing, at every
machine an execution reaches. -/
theorem firstCase_beginsUnheld (env : Env) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) : BeginsUnheld (firstCaseRun env) m :=
  have met := firstCase_premises env m reach
  beginsUnheld_of_waits (K := fun _ => True) ⟨_, firstCase_waits⟩
    ⟨met.1, met.2.1, reach, firstCase_consts, fun _ _ _ => trivial⟩

example (env : Env) (keeps : RowsKeepHandles (firstCaseRun env))
    (bare : HostValuesHoldNoHandle (firstCaseRun env)) (exits : ExitsWalkTheirType (firstCaseRun env))
    (starts : StartsWalkTheirType (firstCaseRun env)) (rows : RowsKeepHandleTypes (firstCaseRun env)) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) :
    (firstCaseRun env).Reached m ∧ BeginsUnheld (firstCaseRun env) m ∧ (firstCaseRun env).AgreedRun m ∧
      HandlesCountedIn m :=
  have met := firstCase_premises env (Machine.start firstCaseCode) (.refl _)
  reached_of_realizes (R := firstCaseRun env) met.1 met.2.1 firstCase_consts keeps bare exits starts
    ⟨_, firstCase_waits⟩
    (fun x hx => ((firstCase_premises env x hx).2.2.2.2.2.2 x hx (.refl _)).contents.toStatesFit)
    rows firstCase_literals m reach

end OwnFixture
