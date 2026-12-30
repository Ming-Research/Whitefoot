import Whitefoot.DescribeProof.Returns.Supplied
import Whitefoot.OwnProofs.SuppliedWaiting
import Whitefoot.OwnProofs.WholeRuns
import Fixtures.CalleeNames
import Fixtures.SuppliedCallStates
import Fixtures.SuppliedWaiting

/-! # One call through a formal with renamed reference parameters

The fixture supplies the choice of actual. The ordinary row builder evaluates
the two operands and binds them using the linked declaration.
-/

namespace JoinAppend

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

private def byte : Ty := .int 8 false
private def slots2 := Ty.prelude "Slots" [byte] [.lit 2]

private def program (direct : Bool) : Prog :=
  let call := if direct then "append(destination: &a, source: &b);" else "join(to: &a, from: &b);"
  { what := "two nonempty windows"
    text := FirstCaseCorners.textOf (mainOf [
      "  let a = slots_new::<u8, 2>();", "  let b = slots_new::<u8, 1>();",
      "  place_back(window: &a, value: 5_u8);", "  place_back(window: &b, value: 7_u8);",
      "  " ++ call, exits "0_u8"])
    picks := [("slots_new", [byte], [.lit 2]), ("slots_new", [byte], [.lit 1]),
      ("place_back", [slots2, byte], []), ("place_back", [slots1, byte], []), ("append", [slots2, slots1], [])]
    typed := fun prm => { prm with callee := fun src path =>
      if path == ["join"] then .external "append" else prm.callee src path }
    env := ends 0 0 }

local instance : DecidableEq Ty := Ty.decEq

private abbrev Pt := CallPoint SourcePt

/-- Isolate the event lookup from the binding check. An update pushes
a frame. A tail transfer does not leave a waiting caller. -/
private def readsUpdate : Bool := Id.run do
  let points : NodeMap Nat Ty := {
    node := fun p => if p == 0 then some (0, 0) else none
    supplied := fun p => if p == 1 then some ⟨2, 4, true, none⟩ else none }
  let read := fun (ev : Ev Ty) =>
    let caller : Body Ty := { nodes := [{ evs := [ev] }] }
    WaitEdge.incoming [caller, {}, {}] points 0 (.call 1 [] [] 2)
  let some edge := read (.update (wholeOf "a") 1 [] []) | return false
  return edge.node == 0 && edge.formal == 1 && edge.actual == 2 &&
    (read (.call 1 [] [] [] true)).isNone

#guard readsUpdate

private def checkedWait (R : SeqRun (LinkedCode SourcePt) Pt Ty)
    (m : Machine Pt) (g f : Frame Pt) (edge : WaitEdge) : Option (PLift (R.WaitsHeldAt m g f (some edge))) :=
  match caller : R.nodeOf g.point, upper : R.nodeOf.functionAt f.point with
  | some (fn, r), some fa =>
    if ok : waitsHeld R.tc R.prog R.pr m.store fn r g.act fa f.act f.dests (some edge) then
      some ⟨⟨fn, r, fa, caller, upper, ok⟩⟩
    else none
  | _, _ => none

/-- A fragment of the ownership graph. The two windows are live on entry
to the call. Index 1 denotes join, 2 denotes append, and 3 is a duplicate
declaration used to check that signature equality cannot select the target. -/
private def waitingChecks (p : Prog) (direct : Bool) (name : String)
    (l : Linked) (calling g f : Frame Pt) (push : Control Pt) (before after : Machine Pt) : Bool := Id.run do
  let s := before.store
  let t := after.store
  let .source callerPt := g.point | return false
  let .enter 4 := f.point | return false
  let some app := p.spec? name | return false
  let sig := app.fn.boundary
  let x := binderName "a" [0]
  let y := binderName "b" [1]
  let d := hiddenName "result" [4]
  let a := Place.binding g.act x
  let b := Place.binding g.act y
  let formal : Body Ty := {
    params := [("to", slots2, .ref), ("from", slots1, .ref)], results := [.unit]
    row := [⟨.writes, ⟨"to", []⟩⟩, ⟨.writes, ⟨"from", []⟩⟩] }
  let actual : Body Ty := {
    params := sig.bodyParams, results := sig.results
    row := [⟨.writes, ⟨"destination", []⟩⟩, ⟨.writes, ⟨"destination", [.measure Layout.len]⟩⟩,
      ⟨.writes, ⟨"source", []⟩⟩, ⟨.writes, ⟨"source", [.measure Layout.len]⟩⟩] }
  let callee := if direct then 2 else 1
  let graph := fun (ws : List (RPlace Ty)) =>
    let caller : Body Ty := {
      locals := [(x, slots2, .own), (y, slots1, .own), (d, .unit, .own)]
      nodes := [{ evs := [.init x (.op slots2 []), .init y (.op slots1 [])], succ := [1] },
        { evs := [.call callee [.ref (wholeOf x), .ref (wholeOf y)] ws [d] false], succ := [2] }, {}] }
    [caller, formal, actual, actual]
  let whole : List (RPlace Ty) := [wholeOf x, wholeOf y]
  let expanded := whole ++ [⟨.binding x, [.measure Layout.len]⟩, ⟨.binding y, [.measure Layout.len]⟩]
  let prog := graph (if direct then expanded else whole)
  let run := fun (upper : Nat) =>
    let points : NodeMap Pt Ty := {
      node := fun q => if q == calling.point then some (0, 1) else if q == g.point then some (0, 2) else none
      supplied := fun q => if q == .enter 4 then some ⟨upper, 4, true, none⟩
        else if q == .resume 4 then some ⟨upper, 4, false, none⟩ else none }
    let reading : Realized (LinkedCode SourcePt) Pt Ty :=
      ⟨l.code, p.env, p.input.cells, fun _ _ _ => false, prog, points, fun _ _ _ => 0⟩
    reading.run
  let incoming := WaitEdge.incoming prog (run 2).nodeOf
  let some edge := incoming calling.point push | return false
  let .call _ args dests resume := push | return false
  if edge.node != 1 || edge.formal != callee || edge.actual != 2 ||
      (incoming calling.point (.call (.resume 4) args dests resume)).isSome ||
      (incoming g.point push).isSome || (incoming calling.point (.ret [])).isSome then
    return false
  let held := fun store upper (origin : Option WaitEdge) =>
    waitsHeld p.input.cells prog (fun _ _ _ => false) store 0 2 g.act upper f.act f.dests origin
  let some old := checkedWait (run 2) before g f edge | return false
  let kept := fun (n : Machine Pt) => (_root_.SuppliedWaiting.keepWait n old.down).isSome
  let missing := fun param => { after with store := t.setRoot (.binding f.act (entryName param)) none }
  let expected := [a, a.below [Layout.len], b, b.below [Layout.len]]
  return callerPt.pos == [4] && callerPt.phase == 15 && f.dests == [Place.binding g.act d] &&
    sig.row == [⟨.writes, "destination", [.part .free], false⟩,
      ⟨.writes, "destination", [.measure "len"], false⟩, ⟨.writes, "source", [.part .filled], false⟩,
      ⟨.writes, "source", [.measure "len"], false⟩] &&
    writesFromRows prog && !writesFromRows (graph (if direct then whole else expanded)) &&
    !writesFromRows (graph [wholeOf x]) &&
    writeEntryPlaces s actual f.act == expected && writeEntryPlaces t actual f.act == expected &&
    kept after && !kept (missing "destination") && !kept (missing "source") &&
    (checkedWait (run 2) after g f edge).isSome &&
    (checkedWait (run 3) before g f edge).isNone && (checkedWait (run 3) after g f edge).isNone &&
    held s 2 (some edge) && held t 2 (some edge) && (held s 2 none == direct) &&
    !held s 3 (some edge) && !held s 2 (some { edge with node := 0 }) &&
    !held s 2 (some { edge with formal := 3 })

private def inspect (direct : Bool) : Option Bool := do
  let p := program direct
  let l ← p.linked
  let layout := CalleeNames.layoutOf l
  let entry ← layout.entry "append#4"
  let main ← l.src.fn? "main"
  let name := if direct then "append" else "join"
  let tok ← (Tree.tokensList main.body).find? (·.text == name)
  let target ← l.prm.target main.name tok.start
  guard (target.name == "append#4")
  let .supplied actual := target.kind | none
  guard (actual == entry)
  let machines := FirstCaseCorners.picked l.code p.env 200 (Machine.start l.code)
  let (m, g, push) ← machines.findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ ctl :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    let .call (.enter 4) _ _ _ := ctl | none
    some (m, g, ctl)
  let .call _ args dests resume := push | none
  let next ← stepBy l.code p.env m []
  let st ← next.strand? []
  let [f, waiting] := st.frames | none
  guard (f.point == .enter 4 && waiting.act == g.act && waiting.point == resume &&
    f.dests == dests && f.act != g.act)
  let a := Place.binding g.act (binderName "a" [0])
  let b := Place.binding g.act (binderName "b" [1])
  let x ← args.lookup "destination"
  let y ← args.lookup "source"
  guard (x.targets == some [a] && y.targets == some [b])
  let binds := target.bindsValues [.ref a, .ref b]
  guard (binds args && args.length == 4 &&
    !target.bindsValues [.ref b, .ref a] args && !binds (args.take 3) &&
    !binds (args ++ [(entryName "source", y)]) &&
    !binds (args.take 3 ++ [(entryName "source", x)]) &&
    !binds (boundArgs ["to", "from"] [("to", x), ("from", y)]) &&
    args.all fun (n,h) => next.store.root? (.binding f.act n) == some h)
  let .ok out events (.ret [.unit]) := execRow st.reach (Code.rowAt l.code f.point f.act) next.store [] | none
  guard (waitingChecks p direct target.name l g waiting f push next (next.afterRow [] out events))
  let value := fun (s : Store) (q : Place) i => s.get? (q.below (Layout.slotPath i))
  let length := fun (s : Store) (q : Place) => s.get? (q.below [Layout.len])
  guard (value next.store a 0 == some (.owned (codeV 5)) && value next.store b 0 == some (.owned (codeV 7)))
  guard (value out a 0 == some (.owned (codeV 5)) && value out a 1 == some (.owned (codeV 7)) &&
    length out a == some (.owned (.int 64 false 2)) && length out b == some (.owned (.int 64 false 0)))
  let callee := if direct then target.name else name
  let site : CallSite := { callee, args := [
    .ref [⟨.binding (binderName "a" [0]), []⟩], .ref [⟨.binding (binderName "b" [1]), []⟩]] }
  let actualSite := target.executionSite site
  guard (actualSite.args == site.args && (actualSite == site) == direct)
  guard ((layout.entry site.callee == some entry) == direct)
  return layout.entry actualSite.callee == some entry && linkedAt entry == .enter 4 &&
    linkedAt entry != .resume 4

#guard inspect true == some true
#guard (inspect false).isSome
#guard inspect false == some true

#print axioms Kernel.InOrder.incoming_push
#print axioms Kernel.SuppliedWaiting.waitsAt
#print axioms Kernel.SuppliedWaiting.callerAt
#print axioms Kernel.DescribeProof.Returns.Supplied.Run.references

end JoinAppend
