import Whitefoot.SourceRowsRealize
import Fixtures.CalleeNames
import Fixtures.SuppliedCallStates

/-! # One call through a formal with renamed reference parameters

The fixture supplies the choice of actual. The ordinary row builder evaluates
the two operands and binds them using the linked declaration.
-/

namespace CallEntry

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

def byte : Ty := .int 8 false
def slots2 := Ty.prelude "Slots" [byte] [.lit 2]

def program (direct member : Bool) : Prog :=
  let call := if direct then "append(destination: &a, source: &b);" else
    (if member then "ops::" else "") ++ "join(to: &a, from: &b);"
  { what := "two nonempty windows"
    text := FirstCaseCorners.textOf (mainOf [
      "  let a = slots_new::<u8, 2>();", "  let b = slots_new::<u8, 1>();",
      "  place_back(window: &a, value: 5_u8);", "  place_back(window: &b, value: 7_u8);",
      "  " ++ call, exits "0_u8"])
    picks := [("slots_new", [byte], [.lit 2]), ("slots_new", [byte], [.lit 1]),
      ("place_back", [slots2, byte], []), ("place_back", [slots1, byte], []), ("append", [slots2, slots1], [])]
    typed := fun prm => { prm with callee := fun src path =>
      if path == (if member then ["ops", "join"] else ["join"]) then .external "append" else prm.callee src path }
    env := ends 0 0 }

private def inspect (direct : Bool) (member : Bool := false) : Option (Bool × Bool) := do
  let p := program direct member
  let l ← p.linked
  let layout := CalleeNames.layoutOf l
  let entry ← layout.entry "append#4"
  let main ← l.src.fn? "main"
  let name := if direct then "append" else if member then "ops" else "join"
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
  let dest := Place.binding g.act (hiddenName "result" [4])
  let expected := CallPoint.source { pointOf g.point with phase := 15 }
  let matchesEdge := fun (at_ : CallPoint SourcePt) (ds : List Place) (to_ : CallPoint SourcePt) =>
    f.point == at_ && f.dests == ds && waiting.point == to_
  guard (matchesEdge (linkedAt entry) [dest] expected && !matchesEdge (.resume 4) [dest] expected &&
    !matchesEdge (linkedAt entry) [] expected && !matchesEdge (linkedAt entry) [dest] g.point)
  let a := Place.binding g.act (binderName "a" [0])
  let b := Place.binding g.act (binderName "b" [1])
  let x ← args.lookup "destination"
  let y ← args.lookup "source"
  guard (x.targets == some [a] && y.targets == some [b])

  let saved := fun x place => next.store.root? (.binding f.act (entryName x)) == some (Held.ref place)
  let site : CallSite := { callee := if direct then target.name else if member then "ops::join" else name, args := [
    .ref [⟨.binding (binderName "a" [0]), []⟩], .ref [⟨.binding (binderName "b" [1]), []⟩]] }
  -- The exact entry and both saved roots that the call history must account for.
  let installed := layout.entry target.name == some entry && linkedAt entry == f.point &&
    saved "destination" a && saved "source" b
  let named := layout.entry site.callee == some entry &&
    saved (if direct then "destination" else "to") a && saved (if direct then "source" else "from") b
  guard (named == direct)
  let exec := target.executionSite site
  let values := [Held.ref a, Held.ref b]
  let bound := target.bindsValues values
  guard (!target.bindsValues values.reverse args && !bound (args.take 3) &&
    !bound (args ++ [(entryName "source", y)]) &&
    !bound (args.take 3 ++ [(entryName "source", x)]) &&
    !bound (boundArgs ["to", "from"] [("to", x), ("from", y)]))
  let valid := fun (selected : Option CallTarget) (bindings : List (String × Held)) => selected.any fun t =>
    t.name == exec.callee && t.bindsValues values bindings
  guard (valid (some target) args && !valid none args && !valid (some target) args.tail)
  let actual := layout.entry exec.callee == some entry && linkedAt entry != .resume 4 &&
    exec.args == site.args && (exec == site) == direct && bound args &&
    args.all fun (n,h) => next.store.root? (.binding f.act n) == some h
  return (installed, actual)

#guard inspect true == some (true, true)
#guard (inspect false).map Prod.fst == some true
#guard inspect false == some (true, true)

#guard inspect false true == some (true, true)

private def placed : Option Bool := do
  let p := placing 1
  let l ← p.linked
  let (m, g, args, dests, resume) ← (FirstCaseCorners.picked l.code p.env 200 (Machine.start l.code)).findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ (.call (.enter 1) args dests resume) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    some (m, g, args, dests, resume)
  let n ← stepBy l.code p.env m []
  let st ← n.strand? []
  let [f, wait] := st.frames | none
  let w := Place.binding g.act (binderName "w" [0])
  return f.point == .enter 1 && f.dests == dests && dests == [.binding g.act (hiddenName "result" [1])] &&
    wait.point == resume && (pointOf resume).phase == 15 && wait.act == g.act &&
    args == boundArgs ["window"] [("window", .ref w), ("value", .owned (codeV 7))] &&
    args.all fun (x, v) => n.store.root? (.binding f.act x) == some v

#guard placed == some true

private def started (bound : Bool) : Option Bool := do
  let close ← forms.find? (·.what == "a started close")
  let p := if bound then close else { close with text := FirstCaseCorners.textOf (mainOf
    ["  let h = shared_new::<u8>(value: 5_u8);", "  spawn shared_close::<u8>(shared: move h);", exits "5_u8"] " waits") }
  let l ← p.linked
  let (m, g, args, dest, resume) ← (FirstCaseCorners.picked l.code p.env 200 (Machine.start l.code)).findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ (.start (.enter 1) args dest resume walk) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    guard (walk.isNone == bound)
    some (m, g, args, dest, resume)
  let n ← stepBy l.code p.env m []
  let parent ← (readyOf n).lookup []
  let id := g.origin ++ [(m.counts g.origin).started]
  let child ← n.strand? id
  let [f] := child.frames | none
  let h ← m.store.get? (.binding g.act (binderName "h" [0]))
  let main ← l.src.fn? "main"
  let tok ← (Tree.tokensList main.body).find? (·.text == "shared_close")
  let t ← l.prm.target main.name tok.start
  let .supplied pt := t.kind | none
  let expected := if bound then some (Place.binding g.act (binderName "r" [1])) else none
  return t.name == "shared_close#1" && pt == suppliedPt 1 && t.bindsValues [h] args &&
    !t.bindsValues [.owned (codeV 5)] args && f.point == .enter 1 && f.act == (id, 0) && parent.point == resume && parent.act == g.act &&
    child.resultTo == dest && dest == expected &&
    child.resultRelease.isNone == bound && args == [("shared", h)] && n.store.root? (.binding f.act "shared") == some h

#guard started true == some true
#guard started false == some true

private def rangeCopies : Bool :=
  let base := Place.binding ([], 0) "window"
  let key := Place.binding ([], 0) "key"
  let elems := [base.below [1], base.below [0]]
  let t : CallTarget :=
    { name := "take", params := [("page", .rangeRef)], copy := false, kind := .supplied (suppliedPt 0) }
  let captured := Held.range base.run elems [key]
  let binds := t.bindsValues [captured]
  let check := fun v => binds (boundArgs ["page"] [("page", v)])
  check captured && !check (.range key.run elems [key]) &&
    !check (.range base.run elems.reverse [key]) && !check (.range base.run elems [])

#guard rangeCopies

/-- A source callee pushes a frame, unlike the host updates in CallForms. -/
private def updated : Option Bool := do
  let text := FirstCaseCorners.textOf (["fn keep(value: u8) -> r: u8 pure {", "  return value;", "}", ""] ++
    mainOf ["  let x = 5_u8;", "  set x = keep(value: x);", exits "x"])
  let env := ends 0 5
  let l ← CallForms.link text [] [] env
  let (m, g, args, dests, resume) ← (FirstCaseCorners.picked l.code env 200 (Machine.start l.code)).findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ (.call (.source q) args dests resume) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    guard (q.fn == "keep")
    some (m, g, args, dests, resume)
  let n ← stepBy l.code env m []
  let st ← n.strand? []
  let [f, wait] := st.frames | none
  let q := Place.binding g.act (binderName "x" [0])
  let value ← m.store.get? q
  return value == .owned (codeV 5) && args.map Prod.snd == [value] && dests == [q] && f.dests == [q] &&
    wait.point == resume && wait.act == g.act && (pointOf resume).pos == [2] &&
    args.all fun (x, v) => n.store.root? (.binding f.act x) == some v

#guard updated == some true

end CallEntry
