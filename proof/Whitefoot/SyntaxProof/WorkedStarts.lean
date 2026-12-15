import Whitefoot.SyntaxProof.WorkedFacts
import Whitefoot.SyntaxProof.WorkedSegments

/-!
# The worked example's segment starts

The offsets of the example's lines that any line test depending on the lower
word alone selects (`WorkedChars.lean`, "The example's diagnostic
segments"). The test is a variable: nothing here evaluates the FIRST set of
`item`.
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

end Kernel
