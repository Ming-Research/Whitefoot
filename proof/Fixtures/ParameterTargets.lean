import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Fixtures.ReferentCombinations

/-! # Direct uses and future uses through a copied reference (#2263) -/

namespace ParameterTargets

open Kernel Kernel.ReferentVersions

example : ParameterUsesChecked := parameterUsesChecked
example : TargetVersionsHeld := targetVersionsHeld

end ParameterTargets
