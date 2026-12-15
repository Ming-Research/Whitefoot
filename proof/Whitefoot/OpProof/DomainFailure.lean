import Whitefoot.OpProof.Common

/-!
# Domain failures of the operation table [OP-17]
-/

namespace Kernel

/-- A signed quotient can be outside the Domain even with a nonzero divisor. -/
theorem signedMin_domainFails :
    tableOperation .canonical "/" [] [.int 64 true (-(2 ^ 63)), .int 64 true (-1)] =
      .error (domainFailureText "/") := by
  rfl

theorem not_onlyZeroForSigned :
    ¬ ∀ a b : Int, tableOperation .canonical "/" [] [.int 64 true a, .int 64 true b] =
        .error (domainFailureText "/") → b = 0 := by
  intro h
  exact (by decide : (-1 : Int) ≠ 0) (h _ _ signedMin_domainFails)

end Kernel
