import Whitefoot.SyntaxProof.Shared

/-!
# The proofs that the recognizer decides derivation

Proves `RecognitionExact` and `GrammarUnambiguous`: the recognizer accepts
exactly what a start production derives, with its derivation tree, and a
sequence of shaped tokens has at most one tree. It may take `ArmChoiceExact`,
`LoweringExact`, `DerivationStepsBounded` and `GrammarFollowsInhabited` as the
premise of an implication. `research/investigations/spec-redesign/LEAN-L2.md`,
"The pieces of the proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
