import Whitefoot.OverlapCaseProof.PremisesTest

open Kernel

partial def failing (c : SiteCode) (env : Env) (tests : List (String × (Machine SourcePt → Bool)))
    (m : Machine SourcePt) (acc : List Nat) : List Nat :=
  let acc := (acc.zip tests).map fun (n, t) => if t.2 m then n else n + 1
  (nextMachines c env m).foldl (fun a x => failing c env tests x a) acc

def pieces (e : Env) : List (String × (Machine SourcePt → Bool)) :=
  let c := overlapCaseCode
  let S := overlapCaseSitesOf
  let J := overlapCaseCode.judges
  let u := e.unordered
  [("machines", fun _ => false), ("checkedAt", checkedAt c e ([], 0)), ("rootChooses", rootChoosesAt c ([], 0)),
    ("readsNoInput", readsNoInput c), ("sites", sitesAtChoice e J S c), ("local", rowsStayLocalAt c u),
    ("counted", handlesCountedAt), ("noCells", noCellsAt c), ("covered", coveredInB S), ("copyNames", copyNamesAt c),
    ("solo", soloRowsAt c u), ("doneOrInner", doneOrInnerStepB c u), ("resources", resourcesB),
    ("firstFrame", firstFrameChecks S c), ("orders", ordersWithin 0 1 1),
    ("ordersLive", fun m => m.ended.isSome || ordersWithin 0 0 0 m)]

def say (what : String) (e : Env) : IO Unit := do
  let ts := pieces e
  let r := failing overlapCaseCode e.unordered ts (Machine.start overlapCaseCode) (ts.map fun _ => 0)
  IO.println s!"COUNT premises {what}: {(ts.map (·.1)).zip r}"

#eval say "in order" {}
#eval say "taken" overlapTaken
