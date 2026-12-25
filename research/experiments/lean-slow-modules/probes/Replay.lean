import Whitefoot.FirstCaseProof.WalkTest
namespace Kernel
#eval (firstCaseFrontier.length, firstCaseFrontier.length / firstCaseParts + 1)
theorem replay : (List.range 6).all (fun k =>
    ((firstCaseFrontier.drop (k * (firstCaseFrontier.length / firstCaseParts + 1))).take
      (firstCaseFrontier.length / firstCaseParts + 1)).all fun p =>
      (machineAt firstCaseCode ({} : Env).unordered firstCasePhase p 0 (Machine.start firstCaseCode)).isSome) = true := by
  decide +kernel
end Kernel
