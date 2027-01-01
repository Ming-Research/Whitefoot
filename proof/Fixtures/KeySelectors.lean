import Fixtures.MapMeasures
import Fixtures.DescriptorBorrows
import Fixtures.DeclaredPlaces
import Whitefoot.TypingStatements

namespace Kernel.DescriptorTests.KeySelectors
open PageSelectors (word)

/-- `want` has the absolute start of the run that the selector names and the
numbers of its slots. An empty segment has a start too. -/
private def checkKey (ty expr : String) (i : Nat) (want : Option (Nat × List Nat))
    (reads : List Nat) (tape : Tape MT) : Option (Bool × Bool × Bool) := do
  let src := readSource (.node "program" (judgedItems (linesBytes [
    "fn f(m: &ConcurrentHashMap<u8>, s: &" ++ ty ++ "<u8>, i: u64) -> result: unit reads(m), reads(s) {",
    "  let r = &m^[" ++ expr ++ "];", "  return unit;", "}"])))
  let f ← src.fn? "f"
  let p ← (typedExprs f).findSome? fun (_, e) => match e.kids with
    | [.node "atom" [.node "borrow_expr" [_,p]]] => some p
    | _ => none
  let step ← p.kids.getLast?
  let [_,a,_] := step.kids | none
  let seg := ty == "Segments"
  let prm := { params with storage := fun _ => storage seg, key := fun _ k =>
    match k.kids with | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes | _ => none }
  let v := if seg then L3.segmentsMake [2,0,3] (.int 8 false 7)
    else OwnFixture.storage 6 8 0 (List.replicate 6 (some (.int 8 false 7)) ++ [none,none])
  let st := (store v i).setRoot (binding "m").root (some (.ref (binding "map")))
  let owner := binding "owner"
  let places := (want.elim [] (·.2)).map fun j => owner.below (Layout.slotPath j)
  let index := if expr == "&s^.all" then [] else [binding "i"]
  let beforeBytes := [binding "s"] ++ index ++ reads.map fun j => owner.below [j]
  let plain := evaluate prm st a == want.map fun (start, _) =>
    (Held.range { owner.run with start := some start } places [], beforeBytes)
  let scope := ("m","m") :: names
  let row : Row Place := withPlace prm src ([],0) scope 60 p fun q => .finish (.goto q.place)
  let inputs := row.keyInputs {} st
  let keyed := inputs.map (·.1.place) == binding "m" :: (beforeBytes ++ places) &&
    match execRow {} row st [] with
    | .ok _ _ (.goto q) => want.isSome && q == (binding "map").entry (List.replicate places.length 7)
    | .stuck _ => want.isNone
    | _ => false
  let types : SourceTypes MT :=
    { literal := fun _ => some word, truth := word, row := fun _ _ _ => none,
      construction := fun _ => none, runs := fun _ _ => none }
  let path := Walk.place types table prm src scope .start 60 p
  let ts := [some (.ref : Kind MT),some .ref] ++ tape ++ [some .keyByte]
  let replay := KeySite.formations { fn := "f", pos := [0] } ([],0)
    (inputs.map Prod.snd) (Walk.sites path ts) []
  let typed := match Walk.run path ts with
    | .ok (_, []) => replay.map (·.2.places) == want.toList.map fun _ => places
    | _ => false
  return (plain, keyed, typed)

private def checks := [
  checkKey "Segments" "&s^[i]" 2 (some (2, [2,3,4])) [Layout.bounds] [w,none],
  checkKey "Segments" "&s^[i]" 1 (some (2, [])) [Layout.bounds] [w,none],
  checkKey "Segments" "&s^[i]" 3 none [Layout.bounds] [w,none],
  checkKey "Segments" "&s^.all" 0 (some (0, [0,1,2,3,4])) [Layout.cap] [w],
  checkKey "Paged" "&s^.pages[i]" 1 (some (4, [4,5])) [Layout.len,Layout.head,Layout.cap] [w,w,w,w],
  checkKey "Paged" "&s^.pages[i]" 2 none [Layout.len] [w,w,w,w]]

#eval show IO Unit from
  OwnFixture.expectEq "selector, key and replay" checks (List.replicate 6 (some (true,true,true)))

end Kernel.DescriptorTests.KeySelectors
