import Whitefoot.FirstCaseProof.WalkTest
open Kernel
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def fsize : Nat → Nat → Machine SourcePt → Nat × Bool
  | 0, _, _ => (0, false)
  | n + 1, p, m =>
    let ms := nextMachines firstCaseCode ({} : Env).unordered m
    let r := ms.map fun m' => fsize n (firstCasePhase p m') m'
    (1 + (r.map (·.1)).foldl (·+·) 0,
      firstCaseNode m && (if ms.isEmpty then firstCaseEndsWell p m else r.all (·.2)))
#eval do
  let env := ({} : Env).unordered
  let start : Machine SourcePt := Machine.start firstCaseCode
  say s!"COUNT whole {fsize 40 0 start}"
  for d in [10, 12, 14, 16, 18, 20, 22, 24] do
    let ps := pathsAt firstCaseCode env d start
    let sizes := ps.map fun p => match machineAt firstCaseCode env firstCasePhase p 0 start with
      | some (a, m) => (fsize (40 - d) a m).1
      | none => 0
    say s!"COUNT depth {d}: {ps.length} paths, largest {sizes.foldl max 0}, sum {sizes.foldl (·+·) 0}"
