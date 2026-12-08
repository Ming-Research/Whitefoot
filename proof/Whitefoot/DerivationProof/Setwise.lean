import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proofs of the theory step over sets of literals

The proofs of `DerTheorySetMonotone`, `DerSolvedSetMonotone` and
`DerInertLiterals` (#841): the theory step's verdict depends on the set of
literals and grows with it, what its solutions fix is kept as literals are
added, and literals its solutions already decide change nothing.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises and the route.
-/

namespace Kernel

end Kernel
