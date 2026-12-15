import Whitefoot.SyntaxProof.WorkedStarts

/-!
# The worked example's diagnostic segments

The example's segments are those of some choice of which of `alias`, `enum`
and `fn` start a segment (`WorkedChars.lean`, "The example's diagnostic
segments"). They are derived for a record kind that is a variable, so that
the line test `isStart` stays opaque and nothing evaluates the FIRST set of
`item`.
-/

namespace Kernel

/-- The example's segments, for the line test of any record kind. -/
theorem segments_kind (k : RecordKind) :
    segments k exBytes = segsFormula (isStart k aliasB) (isStart k enumB) (isStart k fnB) := by
  have hne : ¬ (exBytes.isEmpty = true) := by
    have h : exBytes.isEmpty = false := rfl
    rw [h]
    exact Bool.false_ne_true
  rw [segments, ite_eq_right hne, startsFrom_eq, exBytes_length,
    filter_starts (isStart k) (fun _ _ h => isStart_congr h) (fun _ h => isStart_none h)]
  simp only [segsFormula, List.reverse_nil, List.nil_append]

/-- The example's segments are those of some choice of which of `alias`,
`enum` and `fn` start a segment; the choice is left opaque. -/
theorem segments_ex : ∃ a e f, segments .source exBytes = segsFormula a e f :=
  ⟨isStart .source aliasB, isStart .source enumB, isStart .source fnB, segments_kind .source⟩

end Kernel
