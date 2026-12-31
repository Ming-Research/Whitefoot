module

public import Whitefoot.SyntaxProof.WorkedChars

/-!
# The worked example's tokens pass terminal membership

The kernel checks that every token of the worked example's derivation tree
is shaped, satisfies a terminal predicate and is legal in value, with the
literal tables (`WorkedTables.lean`); `LiteralRecord.lean` reads the check
with the model's tables (`good_tok`).
-/

@[expose] public section


namespace Kernel

/-- Every token of the worked example is shaped, satisfies a terminal
predicate and is legal in value. -/
theorem exItems_tokGood : ∀ t ∈ CTree.ctoksList exItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

end Kernel
