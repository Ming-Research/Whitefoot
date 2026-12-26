import Fixtures.OverlapFacts.Program

/-!
# The second member arrives before the first has written
-/

namespace Kernel.OverlapFacts

theorem second_arrives_early :
    ((arrivals overlapped).any fun x => atSecond x.1 && leftHolds 0 x.2) = true := by decide +kernel

end Kernel.OverlapFacts
