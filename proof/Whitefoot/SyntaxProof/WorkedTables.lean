import Whitefoot.SyntaxProof.WorkedData

/-!
# The reserved words and terminal predicates as literals

The kernel evaluates `reservedWords` and `grammarTerms` once each here, so
that the worked example's checks read the literal tables
(`WorkedToks.lean`, `WorkedDerive.lean`).
-/

namespace Kernel

/-- The reserved words are the literal `wordsLit`. -/
theorem reservedWords_eq : reservedWords = wordsLit := by decide +kernel

/-- The grammar's terminal predicates are the literal `termsLit`. -/
theorem grammarTerms_eq : grammarTerms = termsLit := by decide +kernel

end Kernel
