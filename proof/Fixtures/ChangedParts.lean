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

end ChangedParts
