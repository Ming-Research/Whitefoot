import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel.ReferentVersions

example : LoopsPassTheirEntry := loopsPassTheirEntry
example : LoopHeadersUnderCuts := loopHeadersUnderCuts

end LoopEntryCuts
