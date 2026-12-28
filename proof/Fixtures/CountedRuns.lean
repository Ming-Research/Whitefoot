import Whitefoot.FirstCaseRealizes
import Whitefoot.OwnProofs.MemberConclusions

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

section
variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
include real holds constants keeps bare exits starts waiting contents rows plain

/-- With members run in order. -/
example : ∀ m, OrderedAt R.code R.env m → m.statementsLive :=
  statementObjectsLive_of_realizes real holds constants keeps bare exits starts waiting contents rows plain

example (free : R.MemberFree) :
    ∀ m, Reaches R.code R.env (Machine.start R.code) m → BeginsUnheld R.run m ∧ R.run.Reached m ∧ HandlesCountedIn m :=
  fun m reach =>
    have all := reached_of_realizes free real holds constants keeps bare exits starts waiting contents rows plain m reach
    ⟨all.2.1, all.1, all.2.2.2⟩

end

/-- Both functions of the first case wait. -/
theorem firstCase_waits : WaitsFormed (fun _ => true) firstCaseBodies := by
  decide +kernel

/-- No literal of the first case holds a handle. -/
theorem firstCase_literals : literalsWithoutHandles firstCaseBodies = true := by
  decide +kernel

/-- In the first case a strand that begins a statement holds nothing, at every
machine an execution reaches. -/
theorem firstCase_beginsUnheld (env : Env) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) : BeginsUnheld (firstCaseRun env).run m :=
  have met := firstCase_premises env m reach
  beginsUnheld_of_waits (K := fun _ => True) ⟨_, firstCase_waits⟩
    ⟨Realized.run_realizes (firstCase_memberFree env) met.1, Realized.run_provesHolds (firstCase_memberFree env) met.2.1,
      Realized.run_at.mpr reach, firstCase_consts,
      fun _ _ _ => trivial⟩

example (env : Env) (keeps : RowsKeepHandles (firstCaseRun env))
    (bare : HostValuesHoldNoHandle (firstCaseRun env)) (exits : ExitsWalkTheirType (firstCaseRun env))
    (starts : StartsWalkTheirType (firstCaseRun env)) (rows : RowsKeepHandleTypes (firstCaseRun env)) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) :
    (firstCaseRun env).run.Reached m ∧ BeginsUnheld (firstCaseRun env).run m ∧ (firstCaseRun env).run.AgreedRun m ∧
      HandlesCountedIn m :=
  have met := firstCase_premises env (Machine.start firstCaseCode) (.refl _)
  reached_of_realizes (R := firstCaseRun env) (firstCase_memberFree env) met.1 met.2.1 firstCase_consts keeps bare exits starts
    ⟨_, firstCase_waits⟩
    (fun x here => ((firstCase_premises env x here.1).2.2.2.2.2.2 x here.1 (.refl _)).contents.toStatesFit)
    rows firstCase_literals m reach

end OwnFixture
