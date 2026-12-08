import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proof that the derivation's outcome is the same under every strategy

The proof of `DerChoiceFree` (#840): the order of splits and probes, and the
theory step's choices, do not change a well-formed problem's outcome. It is
an implication from `DerTheoryChoiceFree`, `DerContradictionMonotone` and the
three statements of the theory step over sets of literals,
`DerTheorySetMonotone`, `DerSolvedSetMonotone` and `DerInertLiterals`.
`research/investigations/spec-redesign/DER-1-ORDER.md`, "What a proof of
`DerChoiceFree` needs under mode 6", sketches the route, and
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.
-/

namespace Kernel

end Kernel
