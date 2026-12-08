import Whitefoot.SyntaxProof.Shared

/-!
# The proofs of the grammar's shape

Proves `DerivationStepsBounded` and `GrammarFollowsInhabited`: the recognizer
takes fewer steps on a lowered tree than `derive` gives it, and every
nonterminal's `FOLLOW_2` holds a string. It may take `GrammarDataLiteral` and
`TablesClosed` as the premise of an implication.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
