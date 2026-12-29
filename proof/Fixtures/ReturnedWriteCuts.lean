import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.WindowOperands

/-! # A call's writes under the caller's typed cuts (#2263) -/

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions

example : CallWritesUnderCuts := callWritesUnderCuts

end ReturnedWriteCuts
