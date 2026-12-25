import Fixtures.SecondCaseWalk
open Kernel OwnFixture SecondCaseBody SecondCaseRuns LoweredWalk
theorem nodeOnly : walk secondCaseLowered inputs node (fun (_ : Nat) _ => 0) (fun _ _ => true) 128 0 start = true := by
  decide +kernel
