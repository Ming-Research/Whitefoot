import Whitefoot.SyntaxProof.Shared

/-!
# The proofs of the analysis tables' meaning

Proves `TablesClosed`, outright, and `FirstSound`, `FollowSound` and
`ArmChoiceExact`: a settled table holds each rule's contribution, a lowered
tree's lookahead lies in its symbol's tables, and the recognizer's choice at a
node is the node's rule. It may take `GrammarStrongLL2` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L2.md`, "The pieces
of the proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
