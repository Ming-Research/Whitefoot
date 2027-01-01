module

public import Whitefoot.StateReading
public import Whitefoot.ChapterSettingProof.MeasureSources
public import Whitefoot.SecondCaseState

@[expose] public section


namespace Kernel.StateProof

/-- So a cell asks for a measure of its source alone. -/
theorem SourceCells.sources {σ : StateSetting} (cells : SourceCells σ) : Extend.MeasureSources σ := by
  intro ty m x k src _ r hr y u read
  rw [cells.measures ty m src k r hr] at read
  cases read

theorem firstCaseCells : SourceCells firstCaseStateSetting :=
  ⟨rfl, fun _ _ _ _ _ h => by cases h⟩

theorem secondCaseCells : SourceCells secondCaseStateSetting := by
  refine ⟨rfl, ?_⟩
  intro ty m t x r hr
  change r ∈ (match arrayOf? ty with
    | some (_, n) => if m == "len" then [Rel.cmp .eq (.name x) (.lit 64 false n)] else []
    | none => []) at hr
  split at hr
  · split at hr
    · obtain rfl := List.mem_singleton.mp hr
      rfl
    · cases hr
  · cases hr

theorem chapterCells (I : ChapterInput) : SourceCells I.chapterSetting := by
  refine ⟨rfl, ?_⟩
  intro ty m t x r hr
  change r ∈ I.measureFacts ty m (.name x) at hr
  cases ty with
  | owned t =>
    simp only [ChapterInput.measureFacts] at hr
    split at hr
    case isFalse => cases hr
    cases h : I.measureCell (.owned t) m with
    | none => simp [h] at hr
    | some cell =>
      simp only [h, Option.map_some, Option.getD_some] at hr
      exact cell_no_measure _ _ x cell r hr
  | _ => cases hr

end Kernel.StateProof
