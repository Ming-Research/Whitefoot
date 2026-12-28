import Whitefoot.ChapterSetting
import Whitefoot.StateProof.Measures

namespace Kernel

private theorem cell_no_measure (cells : List MeasureCell) (cap : Option Nat) (k : String)
    (cell : MeasureCell) (r : Rel) (hr : r ∈ cell.facts cells cap (.name k)) :
    r.valueMeasures = [] := by
  by_cases h : cells.contains .capConstant = true <;>
    cases cap <;> cases cell <;> simp [MeasureCell.facts, h] at hr <;> subst r <;> rfl

theorem ChapterInput.measureSources (I : ChapterInput) :
    StateProof.Extend.MeasureSources I.chapterSetting := by
  intro ty m x k src _ r hr y u read
  change r ∈ I.measureFacts ty m (.name k) at hr
  cases ty with
  | owned t =>
    unfold ChapterInput.measureFacts at hr
    cases h : I.measureCell (.owned t) m with
    | none => simp [h] at hr
    | some cell =>
      simp only [h, Option.map_some, Option.getD_some] at hr
      rw [cell_no_measure _ _ k cell r hr] at read
      cases read
  | _ => cases hr

end Kernel
