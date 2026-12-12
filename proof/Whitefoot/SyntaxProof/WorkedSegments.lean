import Whitefoot.SyntaxProof.WorkedChars

/-!
# The worked example's diagnostic segments form

The kernel checks the lower words the worked example's lines begin with,
raw formation of each segment any choice of segment starts gives, and, for
each choice, the offsets of the lines that start a segment and that its
segments are runs of chunks whose tokens are the record's (`WorkedChars.lean`,
"The example's diagnostic segments").
-/

namespace Kernel

/-- Each line of the worked example begins with no lower word, `alias`,
`enum` or `fn`. -/
theorem starts_class : ∀ x ∈ lineStarts 0 true exBytes, wordClass x.2 < 4 := by decide +kernel

/-- The offsets of the worked example's lines that start a segment, for each
choice of the words that start one. -/
theorem starts_bounds (a e f : Bool) :
    ((lineStarts 0 true exBytes).filter fun x => qOf a e f (wordClass x.2)).map (·.1) = boundsAEF a e f := by
  cases a <;> cases e <;> cases f <;> decide +kernel

/-- The worked example's length. -/
theorem exBytes_length : exBytes.length = 1148 := by decide +kernel

/-- Raw formation of each segment any choice gives forms the tokens of its
items. -/
theorem ranges_form :
    ∀ p ∈ allRanges, formsTo (offAt p.1) (sliceAt p.1 p.2) (CTree.ctoksList (runOf p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of the words that start a segment: the segments are the
chunk runs of `cutOf`, each among `allRanges`, and their items' tokens are
the record's. -/
theorem case_facts (a e f : Bool) :
    segsFormula a e f = (adjacent (cutOf a e f)).map (fun p => (offAt p.1, offAt p.2)) ∧
    (∀ p ∈ adjacent (cutOf a e f), p ∈ allRanges) ∧
    (adjacent (cutOf a e f)).flatMap (fun p => CTree.ctoksList (runOf p.1 p.2)) = CTree.ctoksList exItems := by
  cases a <;> cases e <;> cases f <;> decide +kernel

end Kernel
