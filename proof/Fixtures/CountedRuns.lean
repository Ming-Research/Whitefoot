import Whitefoot.FirstCaseRealizes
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

/-- Keep the entry node of the generated program and omit every later node.
The machine still takes its first step. -/
private def entryOnly : Realized SourceCodeK SourcePt String :=
  { firstCaseRun firstCaseEnv with
    nodeOf := { node := fun p => if firstCaseNodeOf p == some (0, 0) then some (0, 0) else none } }

private def nextFrame (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.frames with
    | [] => false
    | f :: _ => m.ended.isNone && st.pending.isEmpty && st.mode == .run && (entryOnly.nodeOf f.point).isNone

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
      · cases runs
      · rename_i f rest stack
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, beq_iff_eq] at runs
        obtain ⟨⟨⟨live, pending⟩, mode⟩, missing⟩ := runs
        have running : RunningFrame entryOnly.code entryOnly.env m [] st f :=
          ⟨Reaches.tail (s := .strand []) (.refl _) step, live, found, pending, mode, rest, stack⟩
        obtain ⟨_, _, here, _⟩ := realizes_at real running
        rw [missing] at here
        cases here

example : entryOnly.AgreedRun (Machine.start entryOnly.code) := by
  apply Realized.AgreedRun.start
  · apply startAgrees
  · apply startShares

example {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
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
