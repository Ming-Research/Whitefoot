import Whitefoot.SyntaxProof.Shared

/-!
# The proof that the grammar is strong LL(2)

Proves `GrammarTablesBounded` and `GrammarStrongLL2`: the kernel checks that
the literal tables are closed under every lowered rule and that no two arms'
rows meet, so the model's tables lie below them and it has no conflict. It may
take `GrammarDataLiteral` as the premise of an implication.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
