import Fixtures.Lowering

/-!
A probe for #1334, run once by a temporary workflow and then deleted: an end
take whose window lies under its own destination, written directly
(`x = take_back(x.w)`) and through a reference (`r = &x.w`, then
`x = take_back(r^)`). It prints whether the judgment accepts each program,
whether every step realizes its node, and the length the model leaves in the
window of the value the take writes.
-/

namespace Probe1334

open Kernel OwnFixture

/-- A node with an empty window. -/
def leaf : Owned := strct [storage 0 0 0 []]

/-- A node whose window holds two nodes. -/
def inner : Owned := strct [storage 2 2 0 [some leaf, some leaf]]

/-- A node whose window holds `inner`. -/
def outer : Owned := strct [storage 1 1 0 [some inner]]

def direct : Lowered :=
  { prog := [{
      locals := [("x", "Node", .own)]
      nodes := [
        nd [.init "x" (.leaf (lit outer))] [1],
        nd [.pop (at_ "x" [.field 0]) "x"] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [.ret (some (.leaf (lit (status 0)))) none] []] }] }

def viaRef : Lowered :=
  { prog := [{
      locals := [("x", "Node", .own), ("r", "Slots<Node>", .ref)]
      nodes := [
        nd [.init "x" (.leaf (lit outer))] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.pop (via "r") "x"] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [.ret (some (.leaf (lit (status 0)))) none] []] }] }

/-- The first strand's first frame. -/
def rootFrame (m : Machine Pt) : Option (Strand Pt × Frame Pt) :=
  match m.strands with
  | st :: _ =>
    match st.frames with
    | f :: _ => some (st, f)
    | [] => none
  | [] => none

/-- The judgment, the realization and the window the take at `pt` leaves. -/
def report (name : String) (L : Lowered) (pt : Pt) : String :=
  let judged := accepted cells L.pr L.prog
  let rejections := (checkOwnership cells L.pr L.prog).map fun r => s!"{r.rule} at node {r.node}"
  let formed := programFormed cells L.pr L.prog
  let typed := callsTyped cells L.prog
  let run := checkRun L
  let unrealized := run.of "realizes"
  let kinds := (run.findings.map (·.1)).eraseDups
  let after :=
    let m := (checkRunUntil L (· == pt)).machine
    match rootFrame m with
    | some (st, f) =>
      if f.point == pt then
        match execRow st.reach (L.rowAt pt f.act) m.store [] with
        | .ok s _ _ =>
          let w := (Place.binding f.act "x").below [0]
          s!"window length after the take {wordAt s w Layout.len}, slot 0 held " ++
            s!"{(s.get? (w.below [Layout.slots, 0])).isSome}, slot 1 held " ++
            s!"{(s.get? (w.below [Layout.slots, 1])).isSome}"
        | _ => "the take's row did not complete"
      else "the run did not reach the take"
    | none => "no root frame"
  s!"{name}: accepted {judged}, rejections {rejections}, formed {formed}, calls typed {typed}, " ++
    s!"unrealized {unrealized}, finding kinds {kinds}; {after}"

#eval IO.println (report "direct" direct (0, 1))
#eval IO.println (report "viaRef" viaRef (0, 2))

end Probe1334
