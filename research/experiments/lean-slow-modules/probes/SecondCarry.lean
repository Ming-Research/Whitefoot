import Fixtures.SecondCaseWalk
open Kernel OwnFixture SecondCaseBody SecondCaseRuns LoweredWalk
theorem full : walk secondCaseLowered inputs (fun _ => true) advance leaf 128 initial start = true := by
  decide +kernel
