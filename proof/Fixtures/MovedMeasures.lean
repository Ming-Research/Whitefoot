import Fixtures.DeclaredPlaces

/-!
# A move of a measure (#2031)

A measure is a `u64` [OP-15], and `move` on a value whose type may be copied is
refused [OWN-16]. The symbolic code has no edge from such a statement, so
acceptance refuses its point: the rows would take the measure's step for a
field, and the acts would read the measure. The same place without `move` is
the read of the measure, and a move of a field named as a measure is one of
the field.
-/

namespace DeclaredPlaces.MovedMeasures

open Kernel Fixture

/-- How many edges leave the row of the statement of `main` at a position, and
its second row where it moves a part. -/
def edges (text : String) (pos : SPos) : Option (Nat × Nat) := do
  let tree ← treeOf text
  let src := readSource tree
  let f ← src.fn? "main"
  let count := fun phase => (symEdgesOf params (declaredParams tree none) src f { fn := "main", pos, phase }).length
  return (count 0, count afterPartMove)

def filled := "  let v = array_filled::<u64, 3>(value: 1_u64);"

/-- An owned field named `len`, in a struct that has no such measure. -/
def holder := "nocopy struct Token {\n  number: u64;\n}\n\nnocopy struct Holder {\n  len: Token;\n}\n\n"

def field (move : String) : String := program holder ["  let t = Token(number: 1_u64);", "  let h = Holder(len: move t);",
  s!"  let y = {move}h.len;"]

#guard (edges (program "" [filled, "  let y = v.len;"]) [1]).map (·.1) == some 1
#guard (edges (program "" [filled, "  let y = move v.len;"]) [1]).map (·.1) == some 0
#guard edges (field "move ") [2] == some (1, 1)

end DeclaredPlaces.MovedMeasures
