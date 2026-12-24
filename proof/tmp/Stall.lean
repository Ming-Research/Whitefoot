
def sayStall (what : String) (e : Env) : IO Unit := do
  match closureOf overlapStallCode e.unordered (fun _ => true) stallFix Machine.sameKeyB 2000 with
  | .closed ms =>
    IO.println s!"COUNT stall {what} {ms.length}, {(ms.filter fun m => !stallNode e (stallFix m)).length} fail the test"
  | .failed _ => IO.println "COUNT stall failed"
  | .outOfFuel => IO.println "COUNT stall out of fuel"
#eval sayStall "in order" {}
#eval sayStall "taken" overlapTaken
#eval do
  for a in [3, 4, 5, 6, 7] do
    for b in [4, 5, 6, 7] do
      let s : List StrandId := [[], [], []] ++ List.replicate a [0] ++ List.replicate b [1]
      let r := match stepsAlong overlapStallCode overlapTaken.unordered s (Machine.start overlapStallCode) with
        | none => "none"
        | some m => s!"{(m.strand? [1]).map fun st : Strand SourcePt => st.completed} {decide (m.store.get? overlapCaseRight = some (Held.owned (.int 64 false 5)))}"
      IO.println s!"COUNT schedule {a} {b}: {r}"
