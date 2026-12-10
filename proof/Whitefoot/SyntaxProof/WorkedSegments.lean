import Whitefoot.SyntaxProof.WorkedChars

/-!
# The worked example's diagnostic segments form

The kernel checks the worked example's column-zero lower words, raw
formation of each segment any choice of segment starts gives, and, for each
choice, that its segments are runs of chunks whose tokens are the record's
(`WorkedChars.lean`, "The example's diagnostic segments").
-/

namespace Kernel

/-- The worked example's column-zero lower words. -/
theorem colWords_ex : colWords 0 true exBytes = colLit := by decide +kernel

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
