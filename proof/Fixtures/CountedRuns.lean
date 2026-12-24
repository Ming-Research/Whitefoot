import Fixtures.OwnershipAtomicRealizes
import Whitefoot.OwnProofs.CountedRuns

/-!
# The joint count takes no liveness premise

`reached_of_realizes` is applied from the realization, the answers, the
constants, the three facts of the rows, which functions wait and the fit of the
states' contents alone: nothing says beforehand that the objects atomic
statements hold live, or that a strand that begins one holds nothing. Applied
to the first case, it leaves the three facts of the rows (#1225): the walk and
the program give the rest.
-/

namespace OwnFixture

open Kernel

example {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) :
    StatementObjectsLive (P := P) R.code R.env ∧
      ∀ m, Reaches R.code R.env (Machine.start R.code) m → BeginsUnheld R m ∧ R.Reached m ∧ HandlesCountedIn m :=
  ⟨statementObjectsLive_of_realizes real holds constants keeps exits starts waiting contents, fun m reach =>
    have all := reached_of_realizes real holds constants keeps exits starts waiting contents m reach
    ⟨all.2.1, all.1, all.2.2.2⟩⟩

/-- Both functions of the first case wait. -/
theorem firstAtomic_waits : WaitsFormed (fun _ => true) firstAtomic.prog := by
  decide +kernel

/-- In the first case a strand that begins a statement holds nothing, at every
machine an execution reaches. -/
theorem firstAtomic_beginsUnheld (env : Env) (m : Machine Pt)
    (reach : Reaches firstAtomic env (Machine.start firstAtomic) m) : BeginsUnheld (firstRealized env) m :=
  have met := firstAtomic_premises env m reach
  beginsUnheld_of_waits (K := fun _ => True) ⟨_, firstAtomic_waits⟩
    ⟨met.1, met.2.1, reach, firstAtomic_consts, fun _ _ _ => trivial⟩

example (env : Env) (keeps : RowsKeepHandles (firstRealized env)) (exits : ExitsWalkTheirType (firstRealized env))
    (starts : StartsWalkTheirType (firstRealized env)) (m : Machine Pt)
    (reach : Reaches firstAtomic env (Machine.start firstAtomic) m) :
    (firstRealized env).Reached m ∧ BeginsUnheld (firstRealized env) m ∧ (firstRealized env).AgreedRun m ∧
      HandlesCountedIn m :=
  have met := firstAtomic_premises env (Machine.start firstAtomic) (.refl _)
  reached_of_realizes (R := firstRealized env) met.1 met.2.1 firstAtomic_consts keeps exits starts
    ⟨_, firstAtomic_waits⟩
    (fun x hx => ((firstAtomic_premises env x hx).2.2.2.2.2.2 x hx (.refl _)).contents) m reach

end OwnFixture
