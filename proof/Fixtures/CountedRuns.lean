import Fixtures.BoundContextSchedules
import Whitefoot.OwnProofs.CountedRuns

/-!
# The joint count takes no liveness premise

`reached_of_realizes` is applied from the realization, the answers, the
constants and the three facts of the rows alone: nothing says beforehand that
the objects atomic statements hold live.
-/

namespace OwnFixture

open Kernel

example {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) :
    StatementObjectsLive (P := P) R.code R.env ∧
      ∀ m, Reaches R.code R.env (Machine.start R.code) m → HandlesCountedIn m :=
  ⟨statementObjectsLive_of_realizes real holds constants keeps exits starts, fun m reach =>
    (reached_of_realizes real holds constants keeps exits starts m reach).2.2⟩

end OwnFixture

#standard_axioms_only Kernel.reached_of_realizes Kernel.statementObjectsLive_of_realizes
  Kernel.premises_of_realizes
