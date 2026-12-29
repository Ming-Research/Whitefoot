import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.LoopEntries

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel Kernel.ReferentVersions

example : EveryRun fun R src s id fn _ known used history =>
    R.NoLengthReferences src → R.NoEntrySelections src →
    LoopEntryPassed R src s id fn known used history :=
  loopsPassTheirEntry_of

#print axioms PassedEntry.enter
#print axioms PassedEntry.extend

#print axioms LoopBack.passed
#print axioms loopsPassTheirEntry_of

end LoopEntryCuts
