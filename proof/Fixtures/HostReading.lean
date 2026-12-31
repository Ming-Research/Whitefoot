import Whitefoot.RowsAlong
import Fixtures.ParallelLaws
import Fixtures.ProgramStates

namespace Probe.HostReading
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

private def direct := modules
  "fn run() -> result: unit pure {
  let x = 1_u64;
  let y = 2_u64;
  let a = pkg::a::probe(p: &x);
  let b = pkg::a::probe(p: &y);
  return unit;
}
" "public fn probe(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

private def inspect : IO Unit := do
  let .ok r := readParallel given direct | throw (IO.userError "parallel reading failed")
  let _ := r.built.typeSys
  let some body := r.calls.readings.lookup "main" | throw (IO.userError "no main reading")
  let some self := boundaryOf r.calls.functions "main" | throw (IO.userError "no main boundary")
  let points := r.calls.points
  let [a,b] := r.outer.calls | throw (IO.userError "wrong call count")
  let mut hits := []
  for (c,pos) in [(a,2),(b,3)] do
    let pt : SourcePt := {fn := "main", pos := [pos]}
    let some t := r.code.base.params.target "main" c.offset | throw (IO.userError "missing host")
    let some (i,j) := r.code.nodeOf points.bodies pt | throw (IO.userError s!"no node at {pos}")
    let some site := (body.view.node j).callSite? | throw (IO.userError s!"no call at {pos} / {j}")
    let some boundary := boundaryOf r.calls.functions site.callee | throw (IO.userError "no boundary")
    let some (sig,ty,ws) := declarationOf? r.built r.outer r.input.chapterSetting some t.name
      | throw (IO.userError "no host signature")
    let some d := r.params.declared t.name | throw (IO.userError "no state declaration")
    let o := r.calls.nodeStates "main" j
    unless (t.kind matches .host _ ["p"] false) && !t.waits && site.callee == t.name &&
        (points.sourcePoint i j).map SPt.of == some (SPt.of pt) && body.sites.lookup j == some c.site &&
        (points.layout r.built r.outer).site pt == some ("main",j) &&
        d.params == ["p"] && sig.fn == t.name && sig.formed && MT.ownedTy? ty == some Ty.u64 &&
        ws.map MT.ownedTy? == [some Ty.u64] && boundary.regionsRead r.input.chapterSetting t.name &&
        (eff5Check (o.withRow self) boundary site).isNone do
      throw (IO.userError s!"call {pos}: {i}, {j}, {repr body.sites}, {sig.formed}, {ws.length}")
    hits := (j, t.name) :: hits
  unless hits.length == 2 && (hits.map Prod.fst).eraseDups.length == 2 &&
      (hits.map Prod.snd).eraseDups.length == 1 && r.unread.isEmpty &&
      ParallelLaws.expectedViews (ParallelLaws.testViews r) do
    throw (IO.userError s!"calls {repr hits}, views {ParallelLaws.testViews r}, gaps {r.unread.length}")

#eval inspect

-- The entry snapshot belongs to the enclosing activation. The selector
-- belongs to the child, so exchanging just its name moves it inside.
private def member : MemberAt :=
  ⟨"main", [], ([],0), [], [], [("$inbytes", ([],0))], ["key"]⟩
private def exchange := member.exchange ([1],0)
private def data : Place := ⟨.constant "data", []⟩
private def saved (selector : Place) (es : List Place) : Store :=
  { roots := [(.binding ([],0) "$inbytes", .range data.run [] [selector]),
              (.binding ([2],0) "other", .range data.run es [])] }
private def localKey := Place.binding ([1],0) "key"
private def slot := data.below (Layout.slotPath 0)

#guard heldWellFormed (saved localKey [slot]) ([],0)
#guard !passedRefsOutside ((saved localKey [slot]).renamed exchange) ([],0)
#guard rangesWellFormed ((saved localKey [slot]).renamed exchange)
#guard heldWellFormed ((saved data [slot]).renamed exchange) ([],0)
#guard !rangesWellFormed ((saved data [slot,slot]).renamed exchange)

end Probe.HostReading
