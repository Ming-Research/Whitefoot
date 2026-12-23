import Whitefoot.OpJudgments
import Whitefoot.Realizes

/-! # OP-11 judged on the places chapter 7 resolves -/

namespace Kernel

variable {Ty : Type} [DecidableEq Ty] [Repr Ty]

/-- The exchange `swap p q` as OP-11 judges it in the state before it. -/
def exchangeOf (c : Ctx Ty) (st : AState Ty) (p q : RPlace Ty) : Exchange :=
  { copy := ((c.body.placeTy c.tc p).map c.tc.copy).getD false
    first := reprStr p
    pairs := (exchangePairs c st p q).map fun x => ⟨reprStr x.1, reprStr x.2, judgeLoc c.tc c.proves x.1 x.2⟩ }

theorem exchangeTargetsApart_of_judgeOp11 {c : Ctx Ty} {st : AState Ty} {p q : RPlace Ty}
    (h : (judgeOp11 (exchangeOf c st p q)).accepts = true) : exchangeTargetsApart c st p q = true := by
  unfold judgeOp11 at h
  split at h
  · simp [Verdict.accepts] at h
  · split at h
    · rename_i none
      rw [List.find?_eq_none] at none
      unfold exchangeTargetsApart
      rw [List.all_eq_true]
      intro x mem
      have := none _ (List.mem_map.mpr ⟨x, mem, rfl⟩)
      simpa [bne] using this
    · simp [Verdict.accepts] at h

end Kernel
