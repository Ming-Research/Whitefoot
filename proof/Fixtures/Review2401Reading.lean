-- Re-evaluate the three reader probes in the review build and check the offsets explicitly.
import Whitefoot.RowsAlong
import Fixtures.ParallelLaws
import Fixtures.ProgramStates

namespace Probe.Review2401Reading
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
  unless a.offset != b.offset do throw (IO.userError "same callee offset")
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

end Probe.Review2401Reading
namespace Kernel.ReadProgram.Fixtures

/-- The direct call and the application of the generic caller use the
same declaration without a body. Only the formal names its input slot. -/
private def hostTwice (member : Bool) : SourceProgram :=
  let (decl, formal, call, actual) := if member then
    ("interface Stage {\n  fn op(slot: &u64) -> result: u64 writes(slot);\n}\n" ++
     "binding Acting : Stage {\n  op = pkg::a::probe;\n}\n",
     "interface Stage", "Stage::op", "Acting")
    else ("", "fn op(slot: &u64) -> result: u64 writes(slot)", "op", "fn pkg::a::probe")
  modules (decl ++
    "fn apply<" ++ formal ++ ">(x: &u64) -> result: u64 writes(x) {\n" ++
    "  let y = " ++ call ++ "(slot: x);\n  return y;\n}\n" ++
    "fn run() -> result: unit pure {\n  let x = 1_u64;\n" ++
    "  let a = pkg::a::probe(p: &x);\n  let b = apply::<" ++ actual ++
    ">(x: &x);\n  return unit;\n}\n")
    "public fn probe(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

/-- Check the caller's actual instance before inspecting the missing
boundary. A failure to instantiate the generic is a different failure. -/
private def checkHostSites (member : Bool) : IO Unit := do
  let src := hostTwice member
  let b := builtOf given src
  let o := outerOf b
  let key : Modules.Inst := ⟨.decl moduleA "probe", [], []⟩
  let applied : Modules.Inst := ⟨.decl ⟨[], []⟩ "apply", [], [key]⟩
  let [c] := o.calls | throw (IO.userError s!"outer calls: {o.calls.length}, instances: {repr b.parts.instances}")
  let some t := (rowInputs b o (selectedOf b)).target c.caller c.offset
    | throw (IO.userError "missing direct target")
  let direct := lineAt src c.site
  let gaps := o.unread.map fun u => (u.form, lineAt src u.site)
  let call := if member then "Stage::op" else "op"
  let [gap] := o.unread | throw (IO.userError s!"unexpected gaps {repr gaps}")
  let entry : Modules.Inst := ⟨.decl ⟨[], []⟩ "run", [], []⟩
  let selected := ReadRecords.calledInstance given.modules b.parts.typed
  unless selected entry c.site == some key && selected applied gap.site == some key &&
      selected entry gap.site == none && selected applied c.site == none do
    throw (IO.userError s!"direct {repr (selected entry c.site)}, bound {repr (selected applied gap.site)}")
  unless b.parts.instances.contains applied && direct == "pkg::a::probe(p: &x);" &&
      c.caller == "main" && t.name == b.parts.name key && !t.waits &&
      (t.kind matches .host _ ["p"] false) &&
      gaps == [(.boundCall, call ++ "(slot: x);")] && (typingRefusals src).isEmpty do
    throw (IO.userError s!"instances {repr b.parts.instances}, direct {direct} {c.caller} {t.name}, gaps {repr gaps}, typing {typingRefusals src}")

#eval checkHostSites false
#eval checkHostSites true

end Kernel.ReadProgram.Fixtures
