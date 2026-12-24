import Whitefoot.OwnProofs.CountedRuns

/-!
# The joint count takes no liveness premise

`reached_of_realizes` is applied from the realization, the answers, the
constants, the three facts of the rows, which functions wait and the fit of the
states' contents alone: nothing says beforehand that the objects atomic
statements hold live, or that a strand that begins one holds nothing.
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

end OwnFixture
