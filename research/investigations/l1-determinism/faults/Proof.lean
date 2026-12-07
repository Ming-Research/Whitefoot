import Whitefoot

/-!
`Shape.lean`'s lemma on the step of a control, stated for a shape that leaves
the stuck stop out, with the same proof. The lemma is false, since a control
can be stuck, and the check of this file must fail: it shows that a proof that
does not hold fails the check.
-/

namespace Kernel

variable {P : Type}

/-- A next machine or a legal wait. -/
def StrandStep.NextOrWaits : StrandStep P → Prop
  | .next _ _ => True
  | .stop (.waits _) => True
  | _ => False

theorem applyControl_nextOrWaits (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (ctl : Control P) (eff : List Effect) :
    (applyControl env m st f callers ctl eff).NextOrWaits := by
  cases ctl <;> simp only [applyControl] <;> (repeat' split) <;> exact True.intro

end Kernel
