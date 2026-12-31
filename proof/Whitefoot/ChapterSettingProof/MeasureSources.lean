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

theorem ChapterInput.measureSources (I : ChapterInput) :
    StateProof.Extend.MeasureSources I.chapterSetting := by
  intro ty m x k src _ r hr y u read
  change r ∈ I.measureFacts ty m (.name k) at hr
  cases ty with
  | owned t =>
    simp only [ChapterInput.measureFacts] at hr
    split at hr
    case isFalse => cases hr
    cases h : I.measureCell (.owned t) m with
    | none => simp [h] at hr
    | some cell =>
      simp only [h, Option.map_some, Option.getD_some] at hr
      rw [cell_no_measure _ _ k cell r hr] at read
      cases read
  | _ => cases hr

end Kernel
