module

public import Whitefoot.OwnProofs.CallWrites
public import Whitefoot.OwnProofs.WholeRuns

/-! # Direct call paths in the machine's own run -/

@[expose] public section


namespace Kernel

namespace CallWrites

variable {C P Ty : Type} [Code C P] {m n : Machine P}

theorem Direct.onRun (R : Realized C P Ty) (h : Direct R.code R.env m) : RunDirect R.run m :=
  ⟨fun run => h.rows (Realized.run_running.mp run), h.drops⟩

theorem DirectPath.onRun (R : Realized C P Ty) {s : StrandId} {d : Nat}
    (path : DirectPath R.code R.env s d m n) : RunDirectPath R.run s d m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step deep direct _ ih => exact .step _ _ _ src step deep (direct.onRun R) ih

theorem DirectPath.reaches {c : C} {env : Env} {s : StrandId} {d : Nat}
    (path : DirectPath c env s d m n) : Reaches c env m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step _ _ _ ih => exact .step _ _ _ src step ih

end CallWrites

end Kernel
