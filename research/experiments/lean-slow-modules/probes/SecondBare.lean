import Fixtures.SecondCaseWalk
open Kernel OwnFixture SecondCaseBody SecondCaseRuns LoweredWalk
theorem bare : walk secondCaseLowered inputs (fun _ => true) (fun (_ : Nat) _ => 0) (fun _ _ => true) 128 0 start = true := by
  decide +kernel
