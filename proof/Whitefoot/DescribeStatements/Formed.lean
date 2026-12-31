module

public import Whitefoot.DescribeStatements.Premises

/-!
The symbolic code of an accepted program is formed. `DescribeProof/Formed.lean` proves this piece.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 1: the symbolic code is formed (#1910) -/

/-- The symbolic code of an accepted program read truly is formed: `srcCode`
orders its points, and each transfer is formed in the states before it.
Acceptance asks the second itself (`codeFormed_of`), so what a proof adds is
the order. -/
def AcceptedCodeFormed : Prop :=
  ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    CodeFormed (R.setting src) (R.symbolic src) (R.derives src)

end Kernel
