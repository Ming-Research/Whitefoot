import Whitefoot

/-!
# Inputs the statements of part L9 quantify over

`DerFMDecidesRational` quantifies over every list of rows, while `fm` reads a
row's coefficient of an atom as its first entry for that atom
(`Affine.coeff`), which is the coefficient only when the row is sorted and has
no repeated atom. The row `1 + x - x <= 0`, written with `x` twice, has no
rational solution, yet `fm` finds no contradiction in it: eliminating `x`
classes the row by its first entry as an upper bound with no lower bound to
pair, and drops it. The theory step itself never hands `fm` such a row: it
writes every row over the parameters first, which sorts and merges it.
-/

namespace DerStatementCheck

open Kernel.Der

/-- `1 + x - x`, with the atom `x = 0` written twice. -/
def repeatedAtomRow : Affine := ⟨1, [(0, 1), (0, -1)]⟩

/-- `fm` finds the row satisfiable. -/
#guard fm TheoryChoice.first [repeatedAtomRow] == false

/-- At every rational point the scaled row is the denominator, so `<= 0`
holds at none. -/
theorem repeatedAtomRow_scaled (x : Atom → Int) (d : Int) :
    repeatedAtomRow.evalScaled x d = d := by
  simp [repeatedAtomRow, Affine.evalScaled] <;> omega

/-- The row has no rational solution. -/
theorem repeatedAtomRow_infeasible :
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧ ∀ r ∈ [repeatedAtomRow], r.evalScaled x d ≤ 0 := by
  intro ⟨x, d, hd, h⟩
  have := h repeatedAtomRow (by simp)
  rw [repeatedAtomRow_scaled] at this
  omega

end DerStatementCheck
