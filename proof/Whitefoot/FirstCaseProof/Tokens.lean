module

public import Whitefoot.FirstCase
public import Whitefoot.SyntaxProof.WorkedChars

/-!
# The first case's tokens pass terminal membership

The kernel checks that every token of the first case's derivation tree is
shaped, satisfies a terminal predicate and is legal in value, with the
literal tables (`SyntaxProof/WorkedTables.lean`); `SyntaxProof/LiteralRecord.lean`
reads the check with the model's tables.
-/

@[expose] public section


namespace Kernel

/-- Every token of the first case is shaped, satisfies a terminal predicate
and is legal in value. -/
theorem firstCase_tokGood : ∀ t ∈ CTree.ctoksList firstCaseItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

end Kernel
