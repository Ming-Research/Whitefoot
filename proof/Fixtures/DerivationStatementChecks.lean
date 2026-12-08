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

-- `fm` finds the row satisfiable.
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

/-! ## A range fact with two reads at one placeholder atom

The fact's meaning (`Schema.readVals`, `Schema.atTuple`) gives the atom the
first read's value, while its instance (`bindSchema`, `substGet`) puts the
last read in its place. Here the fact says the read of version 1 at `x` is
zero for `x` in `0..1`, and the instance says the read of version 2 at `0`,
the problem's read `0`, is zero, which proves the obligation `r0 == 0`. -/

def dupSchema : Schema :=
  { vars := [⟨5, Affine.ofConst 0, some (Affine.ofConst 1)⟩],
    concls := [(Lit.eq (Affine.var 10), [])],
    reads := [⟨10, 1, [.sub (Affine.var 5)]⟩, ⟨10, 2, [.sub (Affine.var 5)]⟩] }

def dupProblem : Problem :=
  { facts := [], schemas := [dupSchema], reads := [⟨0, 2, [.sub (Affine.ofConst 0)]⟩],
    goal := .rel (.eq (Affine.var 0)), next := 11 }

#guard decide dupProblem.WellFormed
#guard deriveCanon dupProblem == .proved

/-- Version 1 holds zero everywhere, version 2 seven; the read `0` is seven. -/
def dupI : Interp :=
  { val := fun a => if a = 0 then 7 else 0, dom := fun _ _ => false,
    mem := fun v _ => if v = 2 then 7 else 0 }

theorem dupI_model : Model dupProblem dupI where
  facts := by simp [dupProblem]
  bounds := by simp [dupProblem]
  ranges := by simp [dupProblem]
  schemas := by
    intro s hs xs _ _ _ c hc _
    simp [dupProblem] at hs
    subst hs
    simp [dupSchema] at hc
    subst hc
    simp [Lit.holds, Affine.eval, Affine.var, Schema.atTuple, Schema.readVals, dupSchema, dupI]
  reads := by
    intro r hr
    simp [dupProblem] at hr
    subst hr
    simp [dupI]
  vers := by simp [dupProblem]
  joins := by simp [dupProblem]

theorem dup_goal_fails : ¬ dupProblem.goal.holds dupI := by
  simp [dupProblem, Goal.holds, Lit.holds, Affine.eval, Affine.var, dupI]

end DerStatementCheck
