import Fixtures.HeaderChanges
import Fixtures.SourceStates

/-!
# The parts of a value a loop's changed place takes (STATE-5)

A header's version is the entering value with the parts its changed places
name taken from another value. These are such values, over types with enums,
arrays, windows and recursion. A place names a payload's part only where the
value holds the payload's variant, for a write through one variant does not
change what is read through another. A place below a prefix names its own
path's parts from every value below the prefix, at any depth.
-/

namespace ChangedParts

open Kernel Fixture

private def int (n : Int) : Owned := .int 64 false n
private def parts (ps : List Owned) (tag : Nat := 0) : Owned := .agg false tag (Parts.ofList (ps.map some))
private def word : Whitefoot.Ty := .int .u64

/-! ## An enum that holds another variant -/

/-- `struct S { p1: Pair; p2: Pair; e: E; }` with `enum E { A(g: Other); B(h: Pair); }`. -/
private def enums : TypeDecls := {
  structs := [("Pair", [("left", word), ("right", word)]), ("Other", [("foo", word)]),
    ("S", [("p1", .named ["Pair"]), ("p2", .named ["Pair"]), ("e", .named ["E"])])]
  enums := [("E", [("A", [("g", .named ["Other"])]), ("B", [("h", .named ["Pair"])])])] }

private def holdsA (n : Int) : Owned := parts [parts [int n]] 0
private def holdsB (l r : Int) : Owned := parts [parts [int l, int r]] 1
private def whole (a b c d : Int) (e : Owned) : Owned := parts [parts [int a, int b], parts [int c, int d], e]

/-- The entering value `o` with what the places name taken from `h`. -/
private def atS (places : List ChangedPlace) (o h : Owned) : Owned :=
  headerOverlay (sourceStateSettingOf enums) false o h (.named ["S"]) places

private def viaB : ChangedPlace := { path := [.field "e", .payload "B" "h", .field "left"] }

-- A known place: the variant held is the written one, or keeps its payload.
#guard atS [viaB] (whole 1 2 3 4 (holdsB 5 6)) (whole 7 7 7 7 (holdsB 7 7)) == whole 1 2 3 4 (holdsB 7 6)
#guard atS [viaB] (whole 1 2 3 4 (holdsA 5)) (whole 7 7 7 7 (holdsA 7)) == whole 1 2 3 4 (holdsA 5)

-- The same below a prefix.
private def anyLeft : ChangedPlace := ({ path := [.field "left"] } : ChangedPlace).belowAny []
#guard atS [anyLeft] (whole 1 2 3 4 (holdsB 5 6)) (whole 7 7 7 7 (holdsB 7 7)) == whole 7 2 7 4 (holdsB 7 6)
#guard atS [anyLeft] (whole 1 2 3 4 (holdsA 5)) (whole 7 7 7 7 (holdsA 7)) == whole 7 2 7 4 (holdsA 5)
-- A write of the whole enum is a place of its own: it keeps neither payload,
-- in either order and whichever variant either value holds.
private def wholeE : ChangedPlace := { path := [.field "e"] }
#guard [holdsA 5, holdsB 5 6].all fun e => [holdsA 7, holdsB 7 7].all fun e' =>
  [[wholeE, anyLeft], [anyLeft, wholeE]].all fun places =>
    atS places (whole 1 2 3 4 e) (whole 7 7 7 7 e') == whole 7 2 7 4 e'
-- A tail that ends above a payload step, and a prefix that is an enum.
private def anyPayload : ChangedPlace := ({ path := [.payload "B" "h", .field "right"] } : ChangedPlace).belowAny []
#guard atS [anyPayload] (whole 1 2 3 4 (holdsB 5 6)) (whole 7 7 7 7 (holdsB 7 7)) == whole 1 2 3 4 (holdsB 5 7)
#guard atS [anyPayload] (whole 1 2 3 4 (holdsA 5)) (whole 7 7 7 7 (holdsA 7)) == whole 1 2 3 4 (holdsA 5)
private def leftOfE : ChangedPlace := ({ path := [.field "left"] } : ChangedPlace).belowAny [.field "e"]
#guard atS [leftOfE] (whole 1 2 3 4 (holdsB 5 6)) (whole 7 7 7 7 (holdsB 7 7)) == whole 1 2 3 4 (holdsB 7 6)

/-! A tail stands for each path below the prefix, so what the place of one
such path takes lies in what the place below the prefix takes. -/

private def tails : List SPath :=
  [[], [.field "p1"], [.field "p2"], [.field "e"], [.field "e", .payload "A" "g"], [.field "e", .payload "B" "h"],
   [.field "p1", .field "left"], [.field "e", .payload "B" "h", .field "right"]]
private def suffixes : List SPath :=
  [[], [.field "left"], [.field "right"], [.field "foo"], [.payload "B" "h"], [.payload "A" "g", .field "foo"]]

private def takes (c : ChangedPlace) (o : Owned) : List Path :=
  c.partsIn (sourceStateSettingOf enums) false o (.named ["S"])

/-- The tails and suffixes whose known place takes a part of `o`, each with
whether the place below the prefix takes it too. -/
private def compared (o : Owned) (cover : SPath → ChangedPlace) : List Bool :=
  tails.flatMap fun t => suffixes.flatMap fun s => (takes { path := t ++ s } o).map fun p =>
    (takes (cover s) o).any (·.isPrefixOf p)

#guard [holdsA 5, holdsB 5 6].all fun e =>
  let seen := compared (whole 1 2 3 4 e) fun s => ({ path := s } : ChangedPlace).belowAny []
  seen.length > 10 && seen.all id
-- Without the unknown tail the place misses some.
#guard (compared (whole 1 2 3 4 (holdsB 5 6)) fun s => { path := s }).any (!·)

/-! ## A recursive type -/

/-- `struct Node { value: u64; extra: u64; next: Link; }` with
`enum Link { End(); More(node: Node); }`. -/
private def chain : TypeDecls := {
  structs := [("Node", [("value", word), ("extra", word), ("next", .named ["Link"])])]
  enums := [("Link", [("End", []), ("More", [("node", .named ["Node"])])])] }

/-- `depth` nodes below a first one: at level `k`, `value k` and `extra k`. -/
private def nodes (value extra : Nat → Int) : Nat → Nat → Owned
  | k, 0 => parts [int (value k), int (extra k), parts [] 0]
  | k, depth + 1 => parts [int (value k), int (extra k), parts [nodes value extra (k + 1) depth] 1]

private def atNode (c : ChangedPlace) (o h : Owned) : Owned :=
  headerOverlay (sourceStateSettingOf chain) false o h (.named ["Node"]) [c]

private def depths : List Nat := [0, 1, 3, 20]
-- The longest goes two steps a level, further than the setting's `partDepth`.
#guard depths.any fun n => 2 * n > (sourceStateSettingOf chain).partDepth
-- The field written below the prefix changes at every level, its sibling at none.
#guard depths.all fun n =>
  atNode (({ path := [.field "value"] } : ChangedPlace).belowAny []) (nodes (fun _ => 1) (fun k => k) 0 n)
      (nodes (fun _ => 9) (fun _ => 9) 0 n) ==
    nodes (fun _ => 9) (fun k => k) 0 n
-- A suffix that enters the next node changes every node's field but the first's.
#guard depths.all fun n =>
  atNode (({ path := [.field "next", .payload "More" "node", .field "value"] } : ChangedPlace).belowAny [])
      (nodes (fun _ => 1) (fun k => k) 0 n) (nodes (fun _ => 9) (fun _ => 9) 0 n) ==
    nodes (fun k => if k == 0 then 1 else 9) (fun k => k) 0 n

/-! ## The elements of an array -/

section
open RelProbe StateProbe StateCounter

private def elems (ps : List Owned) : Owned := .arrayParts 2 (Parts.ofList (ps.map some))
#guard headerOverlay cx false (elems [pairV 1 2 3, pairV 4 5 6]) (elems [pairV 7 8 9, pairV 7 8 9]) (T.arr T.pair)
    [({ path := [.field "hi"] } : ChangedPlace).belowAny []] == elems [pairV 1 8 3, pairV 4 8 6]

/-! ## A window's measure, and a setting that leaves a field out

`cells` of `HeaderChanges.lean` does not list the field `inner` of its cell
among the steps to a value's parts. -/

open HeaderChanges

private def listed : StateSetting :=
  { cells with partSteps := fun t => if setting.sameTy t T.pair then [(.field "inner", T.arr u64)] else tPartSteps t }

private def anyCapacity : ChangedPlace := ({ path := [], word := some "cap" } : ChangedPlace).belowAny []

-- The capacity changes, and the length and the elements are the entering ones.
#guard [2, 3, 4, 8].all fun n =>
  headerOverlay listed false before (HeaderChanges.cell [7, 8] n) T.pair [anyCapacity] == HeaderChanges.cell [7, 8] n
#guard keeps (headerOverlay listed false before (HeaderChanges.cell [9, 9, 9] 4) T.pair [anyCapacity])

-- The setting that omits the field breaks the law on the steps to the parts
-- and leaves the changed capacity out.
theorem omitted_field : ¬ StateLaws cells := fun laws =>
  absurd (List.mem_map_of_mem (f := Prod.fst) (laws.steps_fields T.pair "inner" 0 (T.arr u64) rfl)) (by decide)
#guard anyCapacity.partsIn cells false before T.pair == []
#guard anyCapacity.partsIn listed false before T.pair == [[0, Layout.cap]]
example : (SStep.field "inner", T.arr u64) ∈ listed.partSteps T.pair := List.mem_singleton.2 rfl

end

end ChangedParts
