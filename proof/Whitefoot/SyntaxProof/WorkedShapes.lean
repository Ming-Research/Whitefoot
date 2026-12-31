module

public import Whitefoot.SyntaxProof.WorkedChars

/-!
# The worked example's items are derivations of `item`

The kernel runs the checker of derivation trees (`WorkedChars.lean`) on each
item of the worked example's tree, with the literal reserved words; its
soundness is proved in `WorkedSound.lean`, and `LiteralRecord.lean` reads
the check (`item_shapes`).
-/

@[expose] public section


namespace Kernel

/-- Each item of the worked example's tree is a derivation of `item`. -/
theorem exItems_derive :
    ∀ c ∈ exItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

end Kernel
