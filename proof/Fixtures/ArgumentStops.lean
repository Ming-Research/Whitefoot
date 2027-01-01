import Fixtures.UnreachedReads
import Fixtures.OperationSites

/-!
# A stop in the second argument (#2154)

Exercise the rows in isolation. The first operand reads c, or takes it
as an update target. The second reads p^[i][q^]. Its first subscript
can stop before q is read. Check the cut in the acts and the reason in
the row, with the target present and after its removal.
-/

namespace ArgumentStops

open Kernel ArrayLayoutProbe RowActsInstances UnreachedReads

def checkAt (move : Bool) (i : Nat) : Option (String × Bool × Bool) := do
  let text := if move then "set c = f(a: move c, b: p^[i][q^]);" else "f(a: c, b: p^[i][q^]);"
  let (src, rd, s, q) ← reading false text
  let (st, a, v) ← third i false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let [(some x, first), (some y, second)] := callArgs call.kids | none
  let p ← placeIn s fun t => t.tokens.map (·.text) == ["c"]
  let (head, _) ← atomActs rd "first" 60 (.node "atom" [p])
  let (tail, _) ← atomActs rd "second" 60 second
  let done := head ++ tail
  let stopsAt := fun (n : Nat) (b : Act UnreachedReads.nested) =>
    let pre := done.take n
    stopsBefore st a v pre b && b.place?.any fun path =>
      OperationSites.lastGives (evaluating (path.namesTo 1) pre) b
  let site := done.zipIdx.find? fun (b, n) => stopsAt n b
  let finish := fun _ : List (String × Held) => (.outside "finished" : Row SourcePt)
  let rest := withArgs Fixture.params src act rd.names 60 [(y, second)] finish
  let row := if move then takeUpdated Fixture.params src act rd.names 60 p true fun _ _ => rest
    else withArgs Fixture.params src act rd.names 60 [(x, first), (y, second)] finish
  let .stuck why := execRow {} row a.store [] | none
  let .stuck replay := execRow {} rest a.store [] | none
  guard (why == replay)
  return (why, site.any (fun z => decide (z.2 < head.length)), site.any (fun z => decide (head.length ≤ z.2)))

#guard checkAt false 5 == some (Subscripts.past, false, true)
#guard checkAt true 5 == some (Subscripts.past, false, true)
#guard checkAt false 0 == some ("finished", false, false)
#guard checkAt true 0 == some ("finished", false, false)

/-- A later stop alone cannot supply the presence of an earlier borrow.
The second store deliberately lacks c. It is a row input, with no
claim that an accepted program reaches it. -/
def earlierBorrow (element remove : Bool) : Option (Bool × String) := do
  let operand := if element then "&c[0_u64]" else "&c"
  let (src, rd, s, q) ← reading false s!"f(a: {operand}, b: p^[i][q^]);"
  let (_, a, _) ← third 5 false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let [(some x, first), (some y, second)] := callArgs call.kids | none
  let p := Place.binding act (← rd.names.lookup "c")
  let store := if remove then a.store.setRoot p.root none else a.store
  let one : Row SourcePt := withAtom Fixture.params src act rd.names 60 first fun h =>
    .finish (.endExecution "" [] h)
  let .ok mid _ (.endExecution _ _ (.ref target _)) := execRow {} one store [] | none
  guard (target == if element then p.below (Layout.slotPath 0) else p)
  let both : Row SourcePt := withArgs Fixture.params src act rd.names 60 [(x, first), (y, second)]
    fun _ => .outside "finished"
  let .stuck why := execRow {} both store [] | none
  return (mid.borrowedThere target, why)

-- A whole binding can be borrowed only while it holds a value.
#guard earlierBorrow false false == some (true, Subscripts.past)
#guard earlierBorrow false true == some (false, Subscripts.past)
-- Its element needs the aggregate.
#guard earlierBorrow true false == some (true, Subscripts.past)
#guard earlierBorrow true true == some (false, Subscripts.past)

/-- A local instance with too few parameters loses the stopping operand
in the symbolic zip. This compares row inputs, without assuming that
the source and the instance together form an accepted program. -/
def instanceStop (short : Bool) : Option (Nat × Nat × String × String) := do
  let (src, rd, s, q) ← reading false "f(a: c, b: p^[i][q^]);"
  let (_, a, _) ← third 5 false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let t : CallTarget := {
    name := "f"
    copy := true
    kind := .host "f" [] false
    params := if short then [("a", .owned)] else [("a", .owned), ("b", .owned)] }
  let prm := { Fixture.params with callee := fun _ _ => .external "f", target := fun _ _ => some t }
  let (target, actual) ← instanceOf? prm src "pick" none (.node "expr" [call])
  let paired := (target.params.map (·.1)).zip actual
  let row := targetRow (fun p _ => p) prm src act rd.names 60 target actual (.binding act "result") none
  let .stuck why := execRow {} row a.store [] | none
  let zipped : Row SourcePt := withArgs prm src act rd.names 60 paired fun _ => .outside "finished"
  let .stuck cut := execRow {} zipped a.store [] | none
  return (actual.length, paired.length, why, cut)

#guard instanceStop false == some (2, 2, Subscripts.past, Subscripts.past)
#guard instanceStop true == some (2, 1, Subscripts.past, "finished")

/-- A synthetic row distinguishes failure in the walk from failure in its
continuation. A record already present on entry survives an empty walk. -/
def walkCut (empty : Bool) : Option (String × String) := do
  let (src, rd, s, q) ← reading false "f(a: &c[0_u64], b: p^[i][q^]);"
  let (_, a, _) ← third 5 false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let [(some x, first), (some y, second)] := callArgs call.kids | none
  let args := if empty then [] else [(x, first), (y, second)]
  let run := withArgs (Q := SourcePt) Fixture.params src act rd.names 60 args
  let p := Place.binding act (← rd.names.lookup "c")
  let records : List RowEvent := [.access { kind := .read, place := p } none]
  let .stuck why := execRow {} (run fun _ => .outside "continuation") a.store [] | none
  let result ← match execRow {} (run fun _ => .finish (.ret [])) a.store records with
    | .ok _ [_] (.ret []) => some "returned"
    | .stuck reason => some reason
    | _ => none
  return (why, result)

#guard walkCut true == some ("continuation", "returned")
#guard walkCut false == some (Subscripts.past, Subscripts.past)

/-- Neither host control retains an unwritten reference. These are
isolated row runs, without a claim about reachable stores. -/
def hostBorrow (ends remove : Bool) : Option (Bool × Bool) := do
  let (src, rd, s, q) ← reading false "f(a: &c[0_u64], b: 0_u64);"
  let (_, a, _) ← third 5 false q
  let call ← s.stmt.own.find? (·.prod == "call")
  let t : CallTarget := {
    name := "f"
    copy := true
    kind := .host "f" [] ends
    params := [("a", .ref), ("b", .owned)] }
  let prm := { Fixture.params with callee := fun _ _ => .external "f", target := fun _ _ => some t }
  let (target, actual) ← instanceOf? prm src "pick" none (.node "expr" [call])
  let p := Place.binding act (← rd.names.lookup "c")
  let store := if remove then a.store.setRoot p.root none else a.store
  let row := targetRow (fun p _ => p) prm src act rd.names 60 target actual (.binding act "result") (some default)
  let .ok out _ control := execRow {} row store [] | none
  let present := out.borrowedThere (p.below (Layout.slotPath 0))
  match control with
  | .host "f" [_] _ _ [] _ => return (present, false)
  | .endExecution "f" [_] _ (some _) => return (present, true)
  | _ => none

#guard hostBorrow false false == some (true, false)
#guard hostBorrow false true == some (false, false)
#guard hostBorrow true false == some (true, true)
#guard hostBorrow true true == some (false, true)

end ArgumentStops
