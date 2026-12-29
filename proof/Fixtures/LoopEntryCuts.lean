import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.LoopEntries

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel.ReferentVersions

#print axioms PassedEntry.enter
#print axioms PassedEntry.extend

#print axioms LoopBack.passed
#print axioms loopsPassTheirEntry_of

end LoopEntryCuts
