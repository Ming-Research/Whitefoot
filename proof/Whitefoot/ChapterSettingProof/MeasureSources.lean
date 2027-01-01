module

public import Whitefoot.ChapterSetting
public import Whitefoot.StateProof.Measures

@[expose] public section


namespace Kernel

theorem cell_no_measure (cells : List MeasureCell) (cap : Option Nat) (k : String)
    (cell : MeasureCell) (r : Rel) (hr : r ∈ cell.facts cells cap (.name k)) :
    r.valueMeasures = [] := by
  cases cap <;> cases cell <;> simp [MeasureCell.facts] at hr
  all_goals first | subst r; rfl | rw [hr.2]; rfl

end Kernel
