import Fixtures.OwnershipStrands

/-!
# A probe of the state root before #1223, reverted in the next commit

A shared object's handle `h`, a reference `r` formed to its state, rooted at
the handle's binding as the model names a state root before #1223, then the
handle moved into `g`. The probe reports what the analysis and the frame
checks of the run say, as an error, so the `proof` check shows it.
-/

namespace OwnFixture

open Kernel

/-- `h` shared, `r = &h.state`, then `h` moved into `g`. -/
def movedHandleBefore : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.formRef "r" ⟨.state "h", []⟩] [2],
      nd [.init "g" (.leaf (mv (B "h")))] [3],
      nd [.scopeExit [["r"]]] [4],
      nd [.scopeExit [["h", "g"]]] [5],
      nd [retStatus 0] []] }] }

#eval show IO Unit from do
  let L := movedHandleBefore
  let r := checkRun L
  throw (IO.userError (s!"PROBE accepted {accepted cells L.pr L.prog}, rejections " ++
    s!"{((checkOwnership cells L.pr L.prog).map (·.rule)).take 3}, formed {programFormed cells L.pr L.prog}, " ++
    s!"typed {callsTyped cells L.prog}, findings {r.findings.eraseDups.take 8}, exit {r.exit}"))

end OwnFixture
