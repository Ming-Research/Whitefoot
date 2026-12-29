import Whitefoot.DescribeProof.ReferentVersions.CallValidity

/-! # Occupied writes and fixed parameters across calls (#2263) -/

namespace ReferentWritesTesting

open Kernel Kernel.ReferentVersions

example : EndedStayEnded := endedStayEnded
example : WrittenReferentsThere := writtenReferentsThere

end ReferentWritesTesting
