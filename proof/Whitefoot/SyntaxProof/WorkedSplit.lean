import Whitefoot.SyntaxProof.WorkedFacts
import Whitefoot.SyntaxProof.WorkedSegments

/-!
# The worked example's diagnostic segments

The example's segments are those of some choice of which of `alias`, `enum`
and `fn` start a segment (`WorkedChars.lean`, "The example's diagnostic
segments"). The line test `isStart .source` stays opaque: nothing here
evaluates the FIRST set of `item`.
-/

namespace Kernel

/-- The offsets of the example's lines that a line test selects, when the
test depends on the lower word alone and holds of no line without one. -/
theorem filter_starts (q : Bytes → Bool)
    (hq : ∀ bs bs', lowerWordAt bs = lowerWordAt bs' → q bs = q bs')
    (hn : ∀ bs, lowerWordAt bs = none → q bs = false) :
    ((lineStarts 0 true exBytes).filter fun x => q x.2).map (·.1) = boundsAEF (q aliasB) (q enumB) (q fnB) := by
  have hc : ∀ x ∈ lineStarts 0 true exBytes, q x.2 = qOf (q aliasB) (q enumB) (q fnB) (wordClass x.2) :=
    fun x hx => isStart_class q hq hn x.2 (starts_class x hx)
  rw [List.filter_congr hc]
  exact starts_bounds (q aliasB) (q enumB) (q fnB)

/-- The example's segments are those of some choice of which of `alias`,
`enum` and `fn` start a segment; the choice is left opaque, so that nothing
evaluates the FIRST set. -/
theorem segments_ex : ∃ a e f, segments .source exBytes = segsFormula a e f := by
  have hne : ¬ (exBytes.isEmpty = true) := by
    have h : exBytes.isEmpty = false := rfl
    rw [h]
    exact Bool.false_ne_true
  refine ⟨isStart .source aliasB, isStart .source enumB, isStart .source fnB, ?_⟩
  rw [segments, ite_eq_right hne, startsFrom_eq, exBytes_length,
    filter_starts (isStart .source) (fun _ _ h => isStart_congr h) (fun _ h => isStart_none h)]
  simp only [segsFormula, List.reverse_nil, List.nil_append]

end Kernel
