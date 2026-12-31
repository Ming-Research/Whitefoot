module

public import Whitefoot.Realizes

/-!
# Queries answered over a given store

The judgment that a node's queries hold of a running frame, read over a store that
need not be the machine's.
-/

@[expose] public section

namespace Kernel

/-- The judgment keeps the actual frame and valuation while the source
reading supplies the store. The raw case uses m.store. -/
def AnswersIn {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]
    (c : C) (env : Env) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool)
    (nodes : NodeMap P T) (val : Machine P → Frame P → Valuation)
    (m : Machine P) (viewed : Store) : Prop :=
  ∀ s st f k j, RunningFrame c env m s st f → nodes f.point = some (k, j) →
    ∀ v, KeyVals (val m f) v → ∀ q, pr k j q = true →
      q.answerHolds tc v viewed f.readAct = true

end Kernel
