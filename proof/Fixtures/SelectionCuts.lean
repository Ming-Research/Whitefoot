import Fixtures.RootKeys
import Fixtures.CallViews
import Fixtures.MapMeasures
import Fixtures.ReferentVersionsTesting
import Fixtures.EntryReturnInstances
import Fixtures.ChapterSetting

/-! # Reference formation and the selection saved across a backedge

These are execution prefixes and local controls. The row interpreter does
not establish source acceptance or the premises of the safety theorems.
-/

namespace SelectionCuts

open Kernel

private def outer (x : String) := Place.binding ([], 0) x
private def num (n : Nat) : Held := .owned (.int 64 false n)

private def lookup (s : Store) (act : ActId) (name : String) : Option Held :=
  s.roots.findSome? fun
    | (.binding a x, v) => if a == act && RootKeys.bare x == name then some v else none
    | _ => none

/-- The same three reads on each round. The second version crosses a
body call immediately before borrowing the saved selection's length. -/
private def loopText (call : Bool) : String :=
  (if call then "fn pass(x: u64) -> y: u64 pure {\n  return x;\n}\n\n" else "") ++
  "fn main(es: &Entries<u8>, more: &Entries<u8>) -> status: std::process::ExitStatus reads(es.len), reads(more.len) {\n" ++
  "  let chosen = es;\n  let saved = chosen;\n  let old = &chosen^.len;\n  loop {\n" ++
  "    let a = old^;\n" ++ (if call then "    let echoed = pass(x: a);\n" else "") ++
  "    let kept = &saved^.len;\n    let b = kept^;\n    let fresh = &chosen^.len;\n" ++
  "    let c = fresh^;\n    set saved = chosen;\n    set chosen = more;\n  }\n}\n"

private def runLoop (call : Bool) (ks ls : Prelude.KeySet) : Option (List Bool) := do
  let tree ← DeclaredPlaces.treeOf (loopText call)
  let code : SourceCode := { source := readSource tree, params := { Fixture.params with measure := fun _ _ => some .entries } }
  let m := outer "table"
  let pick := fun (set : Prelude.KeySet) key => (Sel.entries m set).capture [outer key]
  let es := pick ks "first"
  let more := pick ls "second"
  let start : EntryStart :=
    { args := [("es", es), ("more", more)]
      caller := [("table", .emptyMap 0), ("first", ks.owned), ("second", ls.owned)] }
  let initial := Machine.startAt (Code.entry code) [] start
  let σ := { ChapterSettingCases.σ with
    rowPaths := fun _ _ => [{ path := [], selection := .measure "len" }] }
  let view := MT.ref (.one (Ty.prelude "Entries" [Ty.u8]))
  let sig : EntrySig σ :=
    { fn := "main", params := [("es", view, true), ("more", view, true)]
      ranges := [("es", .run), ("more", .run)]
      contract := { params := ["es", "more"], result := "status", requires := [], ensures := [] }
      ctx := {} }
  let frame ← StatementInstances.atPoint initial
  let entry := arrivalRead σ ValidityDigest.ofTrace referentBinding none [] frame initial
  let admitted := EntryReturnInstances.entryB sig entry
  let ms := FirstCaseProbe.picked code {} 40 initial
  let main ← code.source.fn? "main"
  let backs := (ms.zip ms.tail).flatMap fun (before, after) =>
    (stepArrivals before after).filterMap fun sa => do
      guard (sa.how == .back && sa.frame.act == start.act)
      let stmt ← stmtAt main.body sa.frame.point.pos
      let get := lookup after.store start.act
      return (stmt.tokens.map (·.text)).take 2 == ["let", "kept"] &&
        get "old" == some (.ref (m.below [Layout.lengths, ks.keys.length]) [outer "first"]) &&
        get "saved" == some es && get "echoed" == get "a"
  let seen := ms.filterMap fun machine => do
    let f ← StatementInstances.atPoint machine
    guard (f.act == start.act)
    let stmt ← stmtAt main.body f.point.pos
    guard ((stmt.tokens.map (·.text)).take 2 == ["set", "saved"])
    let get := lookup machine.store f.act
    let c ← get "c"
    let chosen ← get "chosen"
    let fresh ← get "fresh"
    return (get, c, chosen, fresh)
  let word := fun n key => Held.ref (m.below [Layout.lengths, n]) [outer key]
  let rounds := (seen.take 2).zipIdx.map fun ((get, c, chosen, fresh), i) =>
    let (set, key) := if i == 0 then (ks, "first") else (ls, "second")
    let expected := fun (s : Prelude.KeySet) k => Held.range m.keyedBase (s.keys.map m.entry) [outer k]
    get "saved" == some (expected ks "first") && chosen == expected set key &&
    get "old" == some (word ks.keys.length "first") && get "kept" == get "old" &&
    fresh == word set.keys.length key && get "a" == some (num ks.keys.length) &&
    (!call || get "echoed" == get "a") && get "b" == get "a" && c == num set.keys.length
  return [admitted, backs.take 2 == (if call then [true, true] else [])] ++ rounds

private def examples : List (Prelude.KeySet × Prelude.KeySet) :=
  [(MapMeasures.twoKeys, MapMeasures.oneKey), (MapMeasures.twoKeys, ⟨2, 18, [[1], [2]]⟩),
   ({}, MapMeasures.oneKey), (MapMeasures.oneKey, {}), ({}, {})]

#eval OwnFixture.expectEq "selection and saved length on two rounds"
  ([false, true].flatMap fun call => examples.map fun (a, b) => runLoop call a b)
  (List.replicate (2 * examples.length) (some [true, true, true, true]))

/-- A re-slice carries its original base and selecting keys even when
neither endpoint contributes an element. -/
private def slice (p : Place) (i j : Nat) : Option Held := do
  let h := Held.range p.run [p.below [Layout.slots, 0], p.below [Layout.slots, 1]] [outer "keys"]
  let row : Row Unit := withRun none h (num i) (num j) fun r =>
    .write (.binding ([], 0) "part") r (.finish (.goto ()))
  let .ok s _ _ := execRow {} row { acts := [([], 0)] } [] | none
  s.root? (.binding ([], 0) "part")

#guard slice (outer "x") 0 0 != slice (outer "x") 2 2
#guard [0, 1, 2].all fun i =>
  slice (outer "x") i i == some (.range ((outer "x").run.advance i) [] [outer "keys"])
#guard slice (outer "y") 1 1 == some (.range ((outer "y").run.advance 1) [] [outer "keys"])
#guard slice (outer "x") 1 2 == some (.range ((outer "x").run.advance 1) [(outer "x").below [Layout.slots, 1]] [outer "keys"]) &&
  (slice (outer "x") 2 3).isNone

/-- Removing a field need not erase its address. Contrast the last step
into a hole with a step *through* it, and with consuming the root. -/
private def holes : Option (List (Bool × Bool × Bool)) := do
  let root := outer "p"
  let a := root.below [0]
  let b := root.below [1]
  let pair := Owned.agg false 0 (Parts.ofList [some (.int 64 false 1), some (.int 64 false 2)])
  let s : Store := { acts := [([], 0)], roots := [(root.root, .owned pair)] }
  let t ← s.put a none
  let u ← t.put root none
  return [(s, a), (t, a), (t, a.below [0]), (t, b), (t, root), (u, root)].map fun (store, p) =>
    (store.placeExists p, store.borrowedThere p, (store.get? p).isSome)

#guard holes == some [(true, true, true), (true, true, false), (false, false, false),
  (true, true, true), (true, true, true), (true, false, false)]

section Moves
open OwnCounter OwnFixture

/-- Source ownership consumes the owner of the moved field before
the next statement can bind a reference below that owner. -/
private def movedOwner (moveFirst : Bool) (field : Nat) : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("i", "Inner", .own),
        ("r", if field == 0 then "Inner" else "u64", .ref)]
      nodes := [
        nd ([.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] ++
          (if moveFirst then [.init "i" (.leaf (mv (at_ "o" [.field 0])))] else []) ++ [.scopeExit []]) [1],
        nd [.formRef "r" (at_ "o" [.field field])] [2],
        nd [.scopeExit [if moveFirst then ["r", "i"] else ["r", "o"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "reference after moving a field"
  ([false, true].flatMap fun moved => [0, 1].map fun field => rejectionsOf (movedOwner moved field))
  [[], [], ["OWN-17 at node 1"], ["OWN-17 at node 1"]]

end Moves

section Found
open DeclaredPlaces

/-- Carry a reference into the sibling of a moved field. The raw
machine can be probed even when ownership refuses the source. -/
private def sibling (take : Bool) (arm : Bool) : String :=
  let decl := "nocopy struct Bundle {\n  token: Token;\n  pair: Pair;\n  choice: Choice;\n}\n\n"
  program (purseDecl ++ pairDecl ++ choiceDecl ++ decl)
    (["  let t = Token(number: 1_u64, mark: 2_u64);", "  let p = make_pair(first: 5_u64);",
      "  let c = choose(count: 5_u64);", "  let s = Bundle(token: move t, pair: p, choice: c);",
      "  let n = 0_u64;"] ++ (if take then ["  let taken = move s.token;"] else []) ++
      (if arm then ["  match &s.choice {", "    Missing() => {", "    }",
        "    Taken(amount: a, spare: b) => {", "      set n = a^;", "    }", "  }"]
       else ["  let r = &s.pair;", "  let Pair(left: a, right: b) = r^;", "  set n = a;"]) ++
      ["  let seen = n;"])

private def observedSibling (take arm : Bool) : Option (Bool × List String) := do
  let tree ← treeOf (sibling take arm)
  let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
  let ms := machines code
  let last ← ms.getLast?
  if take then
    guard ((lookup last.store ([], 0) "taken").isSome && (lookup last.store ([], 0) "s").isNone)
    let f ← StatementInstances.atPoint last
    guard (f.point.fn == "main" && f.point.pos == (if arm then [6] else [7]))
  return ((ms.findSome? fun m => lookup m.store ([], 0) "seen") == some (num 5),
    (stopsOf code {} last).filterMap fun
      | (_, .stuck why) => some why
      | _ => none)

private def missingRead := "a read of a place that does not exist, holds no value or does not admit it"

#eval OwnFixture.expectEq "match and destructure a sibling before and after consumption"
  ([false, true].flatMap fun take => [false, true].map fun arm => observedSibling take arm)
  [some (true, []), some (true, []), some (false, [missingRead]), some (false, [missingRead])]

end Found

/-- Both endpoints are legal even at the end of the run. The empty
selections agree on their base and length, including after re-slicing. -/
private def emptyRuns : Option Bool := do
  let tree ← DeclaredPlaces.treeOf (DeclaredPlaces.program "" [
    "  let v = array_filled::<u64, 2>(value: 4_u64);",
    "  let r = &v[0_u64..2_u64];", "  let left = &r^[0_u64..0_u64];",
    "  let right = &r^[2_u64..2_u64];", "  let x = left^.len;", "  let y = right^.len;"])
  let ms := DeclaredPlaces.machines { source := readSource tree, params := DeclaredPlaces.params }
  let base := outer (binderName "v" [0])
  return ms.any fun machine =>
    let get := lookup machine.store ([], 0)
    get "left" == some (.range base.run []) && get "right" == some (.range (base.run.advance 2) []) &&
      get "x" == some (num 0) && get "y" == get "x"

#guard emptyRuns == some true

section Windows
open StateCounter RelProbe StateProbe StateCounter.CallValues

/-- Carry actual row results into the next call. After append empties
the source, a new element must occupy its first slot before it is read. -/
private def transfer : Option (List Bool) := do
  let dst := slots [4] 3
  let src := slots [7] 2
  let ([x, y], out) ← rowGives "append" [(list, dst), (list, src)] | none
  let exposed ← y.setAt [Layout.len] (some (u64V 1))
  let ([z], placed) ← rowGives "place_back" [(list, y), (u64, u 9)] | none
  let ([w], read) ← rowGives "take_back" [(list, z)] | none
  let different := slots [9] 2
  let snapshot := fun (q : Owned) =>
    let a := CallPremisesTesting.arrival "append" [dst, src]
    let st := CallPremisesTesting.entered "append" []
    let v := CallPremisesTesting.valued "append" [dst, q] [dst, q] [x, y] out
    contentValue (evalAll CallPremisesTesting.formals v st) (entryVerName "q^") ==
      captureContents a.entry (.ref (pl "ys"))
  return [ReferentVersionsTesting.alike "append" [] [dst, src] [x, y] out,
    x == slots [4, 7] 3 && y == slots [] 2,
    ReferentVersionsTesting.alike "place_back" [9] [y] [z] placed,
    ReferentVersionsTesting.alike "take_back" [] [z] [w] read,
    z == slots [9] 2 && read == u 9 && w == y,
    !(CallPremisesTesting.judged "append" [] [dst, src] [dst, src] [slots [4, 9] 3, y]).premises,
    snapshot src && !snapshot different,
    ReferentVersionsTesting.leaves "append" [] [dst, different] [dst, src] [x, y] == [false, true],
    (exposed.at? [Layout.slots, 0]).isNone && (rowGives "take_back" [(list, exposed)]).isNone,
    !(CallPremisesTesting.judged "place_back" [9] [y] [y] [exposed]).premises]

#eval OwnFixture.expectEq "transfer then reuse a slot" transfer (some (List.replicate 10 true))

open CallViews.LengthBesideElement

/-- With the reduced layout of CallViews, writing just the length
can expose a difference at the old second slot. -/
private def visible (n : Int) : Bool × Bool :=
  let a := entered [element] 1
  let v := values [element] 1
  let prior := { v with base := fun x =>
    if x == entryVerName "a^" then some (projV [1, 3, n]) else v.base x }
  let writes := places [element] 1 "resize" "a"
  let agrees := fun after => shownAlike (windows [element]) (body [element]) prior a after writes
  (agrees a, agrees (holding [element] 1 [2, 3, 7]))

#eval OwnFixture.expectEq "old second slot before and after length-only exposure"
  [visible 7, visible 9] [(true, true), (true, false)]

end Windows
end SelectionCuts
