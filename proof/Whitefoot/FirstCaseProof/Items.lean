import Whitefoot.FirstCase
import Whitefoot.SyntaxProof.WorkedChars

/-!
# The first case's items are derivations of `item`

The kernel runs the checker of derivation trees (`SyntaxProof/WorkedChars.lean`)
on each item of the first case's tree, with the literal reserved words; its
soundness is proved in `SyntaxProof/WorkedSound.lean`.
-/

namespace Kernel

/-- Each item of the first case's tree is a derivation of `item`. -/
theorem firstCase_items_derive :
    ∀ c ∈ firstCaseItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

end Kernel
