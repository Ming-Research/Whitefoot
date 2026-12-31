import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Whitefoot.TypingStatements
import Whitefoot.OwnProofs.EntryOverlap

/-! # Repeated OP-4 subscripts

Use the two place trees in each conformance program. Supply the map
and byte bindings at entry to the first match. Check both targets,
including the reference retained from before the byte write.
-/

namespace KeyOccurrences
open Kernel

private def act : ActId := ([], 0)
private def loc := Place.binding act
private def array := loc "array"
private def firstByte := array.below [Layout.slots, 0]
private def secondByte := array.below [Layout.slots, 1]
private def table (direct : Bool) :=
  if direct then (loc "record").below [0] else loc "map"

private def params : RowParams :=
  { Fixture.params with
    step := fun _ step => if step.tokens.map (·.text) == [".", "near"] then some 0 else none
    key := fun _ step => match step.kids with
      | [_, .node "atom" [.node "place" _], _]
      | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
      | _ => none }

private def present (n : Nat) := Owned.agg false 1 (.full (.int 64 false n) .nil)
private def absent := Owned.agg false 0 .nil

private def initial : Store :=
  [("map", Held.owned (.emptyMap 0)), ("record", .owned (.agg false 0 (.full (.emptyMap 0) .nil))),
   ("array", .owned (OwnFixture.storage 4 4 0 ([97, 98, 0, 0].map fun n => some (.int 8 false n)))),
   ("key", .range array.run [firstByte, secondByte]), ("bytes", .ref array),
   ("t", .ref (loc "map")), ("root", .ref (loc "record"))].foldl
    (fun s x => s.setRoot (loc x.1).root (some x.2)) ({ acts := [act] } : Store)

private def evaluate (src : Source) (p : Tree) (s : Store) (direct : Bool) : Option Place := do
  let scope := ["root", "bytes", "t", "key"].map fun n => (n, n)
  let row : Row Held := withPlace params src act scope 60 p fun q => .finish (.goto q.borrowed)
  let .ok _ _ (.goto (.ref target [])) := execRow {} row s [] | none
  let refs := if direct then [loc "root", loc "bytes"] else [loc "t", loc "key"]
  let inputs := row.keyInputs {} s
  guard (inputs.map (·.1.place) == refs ++ [firstByte, secondByte])
  return target

private def compareReads (tree : Tree) (direct change : Bool) : Option (Bool × Bool × Bool) := do
  let src := readSource tree
  let name := if direct then "root" else "t"
  let [first, second] := tree.subtrees.filter (fun p =>
    p.prod == "place" && (p.tokens.head?.map (·.text)) == some name &&
      p.tokens.any (·.text == "[")) | none
  let p := table direct
  let missing ← evaluate src first initial direct
  guard (missing == p.entry [97,98] && initial.get? missing == some (.owned absent))
  let s ← initial.put missing (some (.owned (present 2)))
  let s ← s.put (p.entry [7,98]) (some (.owned (present 0)))
  let x ← evaluate src first s direct
  guard (x == missing && s.get? x == some (.owned (present 2)))
  let s ← s.put (loc "held") (some (.ref x))
  let t ← if change then s.put firstByte (some (.owned (.int 8 false 7))) else some s
  let y ← evaluate src second t direct
  guard (y == p.entry (if change then [7,98] else [97,98]))
  let some (.ref old []) := t.get? (loc "held") | none
  let [division] := tree.subtrees.filter (fun e =>
    e.prod == "expr" && e.tokens.any (·.text == "/")) | none
  let final ← t.put (loc "found") (some (.ref (y.below [0])))
  let row : Row Held := withExpr params src act [("found", "found")] 60 division fun h => .finish (.goto h)
  match execRow {} row final [] with
  | .ok _ _ (.goto (.owned (.int 64 false 5))) => guard (!change)
  | .stuck why => guard (change && why == domainFailureText "/")
  | _ => none
  return (x == y, t.get? y == some (.owned (present 2)), old == x && t.get? old == some (.owned (present 2)))

#eval show IO Unit from do
  for (name, direct) in [("op4-pos-one-map-entry-read-twice-by-one-byte-key", false),
      ("op4-neg-a-map-key-s-bytes-written-between-two-reads", true)] do
    let bytes := (← IO.FS.readBinFile ("../tests/conformance/cases/" ++ name ++ ".wf")).toList.map (·.toNat)
    let .derived tree _ := judgeRecord .source bytes | throw (IO.userError name)
    OwnFixture.expectEq name ([false,true].map (compareReads tree direct))
      [some (true,true,true), some (false,false,true)]

end KeyOccurrences

namespace KeyOccurrences

open Kernel

/-- Use the same subscript with a read, a write and a borrow continuation.
The other entry must retain its old value. A bad byte must stop before any
of the continuations runs. -/
private def operations (empty exists_ : Bool) : Option Bool := do
  let p := loc "map"
  let key := if empty then [] else [97,98]
  let slots := if empty then [] else [firstByte,secondByte]
  let other := p.entry (if empty then [97,98] else [])
  let target := p.entry key
  let s ← initial.put other (some (.owned (present 8)))
  let s ← if exists_ then s.put target (some (.owned (present 3))) else some s
  let old := if exists_ then present 3 else absent
  let before := slots.map fun q => (q, AccessKind.read)
  let check (op : Place → Row Held) (result : Held) (after : Owned)
      (extra : List (Place × AccessKind)) : Bool := Id.run do
    let row := Row.mapEntry (.ref p) (.range array.run slots) fun h => match h with
      | .ref q [] => op q
      | _ => .outside "wrong reference"
    let .ok t es (.goto v) := execRow {} row s [] | return false
    unless v == result && t.get? target == some (.owned after) &&
        t.get? other == some (.owned (present 8)) &&
        (RowEvent.accesses es).map (fun a => (a.place, a.kind)) == before ++ extra do return false
    if empty then return true
    let some bad := s.put firstByte (some (.owned (.int 64 false 97))) | return false
    let .stuck "a key element must be a byte" := execRow {} row bad [] | return false
    return (row.keyInputs {} bad).map (·.1.place) == [firstByte]
  return check (fun q => .read q fun h => .finish (.goto h)) (.owned old) old [(target,.read)] &&
    check (fun q => .write q (.owned (present 4)) (.finish (.goto (.ref q))))
      (.ref target) (present 4) [(target,.write)] &&
    check (fun q => .finish (.goto (.ref q))) (.ref target) old []

#eval OwnFixture.expectEq "read, write and borrow"
  ([false,true].flatMap fun empty => [false,true].map (operations empty)) (List.replicate 4 (some true))

end KeyOccurrences
