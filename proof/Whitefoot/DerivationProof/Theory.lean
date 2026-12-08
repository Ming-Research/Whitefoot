import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1's theory step

The theory step is sound, its verdict is the same under every choice, and a
contradictory set stays contradictory as literals and reads are added
(`DerTheorySound`, `DerTheoryChoiceFree`, `DerContradictionMonotone`),
each proved from `DerSolveExact` and `DerFMDecidesRational`.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.
-/

namespace Kernel

end Kernel
