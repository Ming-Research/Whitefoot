import Whitefoot.FirstCaseRealizes
import Whitefoot.OwnProofs.Arrivals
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

-- Even with no successor mapped, the initial handles have their creation types.
private def onlyEntry : Realized SourceCodeK SourcePt String :=
  { firstCaseRun firstCaseEnv with
    nodeOf := { node := fun p => (firstCaseNodeOf p).filter (· == (0, 0)) } }

example : StrandCount.Count onlyEntry (fun _ => 0) (Machine.start onlyEntry.code)
    (some (HandleTypes.startCreations onlyEntry)) := by
  have args := EntryRealized.empty (c := firstCaseCode) (prog := firstCaseBodies) (tc := firstCaseCells)
    (nodeOf := onlyEntry.nodeOf) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
  exact CountSteps.initial (R := onlyEntry) args (by decide +kernel)
    (show namesFormed firstCaseBodies = true by decide +kernel)
    ⟨FirstCaseBody.main, rfl⟩ firstCaseCells_lawful (fun _ eq => (Option.some.inj eq).symm)

-- The count needed for ordering is available before the next row is read.
example {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {u m : Machine P} {src : StepSource}
    (keeps : RowsKeepHandlesAt R u) (exits : ExitsWalkTheirTypeAt R u)
    (bare : ∀ v, PassesThrough R.code R.env u v → HostValuesHoldNoHandleAt R v)
    (starts : ∀ v, PassesThrough R.code R.env u v → StartsWalkTheirTypeAt R v)
    (source : R.Reached u) (run : R.AgreedRun u) (old : CountSteps.Balance R u none)
    (step : stepAt R.code R.env u src = some m) : HandlesCountedIn m := by
  have result := CountSteps.advance_untyped keeps bare exits (StrandJoins.joins_before starts source)
    source run step old
  exact result.elim StrandCount.Count.counted fun done => done.2.1

-- A step gives liveness and the count where it leads. The frames' agreement is
-- the only fact owed there, and may read the liveness just obtained.
example {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {u m : Machine P} {src : StepSource}
    (source : Arrival R u) (past : CountSteps.EvidenceBefore R m) (step : stepAt R.code R.env u src = some m)
    (agree : m.statementsLive → R.AgreedRun m) : m.statementsLive ∧ HandlesCountedIn m :=
  have next := source.step past step agree
  ⟨next.live, next.counted⟩

-- Where the balance is no strong count, the host ended the execution: the
-- handles stay counted and the trace says so.
example {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
    (here : Arrival R m) (ended : ¬ StrandCount.Count R (fun _ => 0) m none) :
    m.ended.isSome = true ∧ HandlesCountedIn m ∧ EndsByHost m.trace :=
  here.balance.resolve_left ended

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
