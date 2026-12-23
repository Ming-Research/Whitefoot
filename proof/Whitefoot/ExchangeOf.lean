import Whitefoot.OpJudgments
import Whitefoot.Realizes

/-! # OP-11 judged on the places chapter 7 resolves -/

namespace Kernel

variable {Ty : Type} [DecidableEq Ty] [Repr Ty]

/-- The exchange `swap p q` as OP-11 judges it in the state before it. -/
def exchangeOf (c : Ctx Ty) (st : AState Ty) (p q : RPlace Ty) : Exchange :=
  { copy := ((c.body.placeTy c.tc p).map c.tc.copy).getD false
    first := reprStr p
    pairs := (exchangePairs st p q).map fun x => ⟨reprStr x.1, reprStr x.2, judgeLoc c.tc c.proves x.1 x.2⟩ }

/-- OP-11 admits an exchange exactly where its operands' type is no copy type
and every possible pair of its targets is equal or disjoint. -/
theorem judgeOp11_accepts {c : Ctx Ty} {st : AState Ty} {p q : RPlace Ty} :
    (judgeOp11 (exchangeOf c st p q)).accepts = true ↔
      ((c.body.placeTy c.tc p).map c.tc.copy).getD false = false ∧ exchangeTargetsApart c st p q = true := by
  unfold judgeOp11 exchangeTargetsApart
  cases copy : ((c.body.placeTy c.tc p).map c.tc.copy).getD false with
  | true => simp [exchangeOf, copy, Verdict.accepts]
  | false =>
    simp only [exchangeOf, copy, Bool.false_eq_true, ↓reduceIte, true_and]
    split
    · rename_i none
      rw [List.find?_eq_none] at none
      simp only [Verdict.accepts, true_iff, List.all_eq_true]
      intro x mem
      have := none _ (List.mem_map.mpr ⟨x, mem, rfl⟩)
      simpa [bne] using this
    · rename_i b found
      simp only [Verdict.accepts, Bool.false_eq_true, false_iff]
      intro all
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      have bad := List.find?_some found
      have good := List.all_eq_true.mp all x mem
      simp only [beq_iff_eq] at bad
      simp [bne, bad] at good

end Kernel
