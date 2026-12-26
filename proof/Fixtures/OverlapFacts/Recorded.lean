import Fixtures.OverlapFacts.Program

/-!
# What the state at the second call records

The first call's postcondition: `left` holds 3.
-/

namespace Kernel.OverlapFacts

theorem second_records :
    (stateAt sym derives secondPoint).map (records · (binderName "left" [0]) 3) = some true := by decide +kernel

end Kernel.OverlapFacts
