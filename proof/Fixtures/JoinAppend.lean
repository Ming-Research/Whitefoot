import Whitefoot.DescribeProof.Returns.Supplied
import Fixtures.CalleeNames
import Fixtures.SuppliedCallStates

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
  let (m, g, args, dests, resume) ← machines.findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ (.call (.enter 4) args dests resume) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    some (m, g, args, dests, resume)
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
  let .ok out _ (.ret [.unit]) := execRow st.reach (Code.rowAt l.code f.point f.act) next.store [] | none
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

#print axioms Kernel.DescribeProof.Returns.Supplied.Run.references

end JoinAppend
