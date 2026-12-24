import Whitefoot.OverlapStall
open Kernel
def sayStall (e : Env) : IO Unit :=
  match closureOf overlapStallCode e.unordered (fun _ => true) stallFix Machine.sameKeyB 2000 with
  | .closed ms => IO.println s!"COUNT stall {ms.length}"
  | .failed _ => IO.println "COUNT stall failed"
  | .outOfFuel => IO.println "COUNT stall out of fuel"
#eval sayStall {}
#eval sayStall overlapTaken
