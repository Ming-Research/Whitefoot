import Whitefoot.Carried

/-!
# An instance the walk of part L11 did not hold of as first written

`LiftMeansParts` states that a carried invariant holds over a read at every
tuple of its subscripts exactly when it holds at the tuples the walk
(`presentTuples`) visits. As first written, the walk followed a subscript
only into a value, while part L4's range reference reads its referent's
elements through a cursor that holds no value (`Cursor.through`), which a
subscript selects in [REF-4]. The walk then visited no element of a range
referent, so it held over `r^` whatever the elements were. No position of
REL-3 has this instance: a range reference owns none of its elements, and
`carriedAtPosition` gives its referent nothing. The statement covers every
read all the same.

The setting below is that instance: a type `arr` whose one owned step is a
subscript to `elem`, `elem` declaring `never(e): 1 < 0`, which no value
satisfies, and a root `r` holding a range reference to one element. The
`#guard`s check that the read is defined through the range reference, that
the instance at subscript 0 is false, and that the walk, which now takes a
range referent's offsets (`subscriptsAt`), visits that element and fails.
`research/investigations/spec-redesign/LEAN-L11.md` records the correction.
-/

namespace InvariantCounter

open Kernel

inductive T where
  | arr
  | elem
  deriving DecidableEq, Repr

def tElement : T → Option T
  | .arr => some .elem
  | .elem => none

/-- A setting in which every type's referent is `arr`, and every reference
is valid. -/
def base : RelSetting where
  Ty := T
  sameTy a b := a == b
  named _ := none
  int _ _ := T.elem
  isInteger _ := false
  unsigned _ := false
  isEquality _ := true
  variants _ := none
  field _ _ := none
  payloadField _ _ _ := none
  accessible _ _ := true
  referent _ := some T.arr
  element := tElement
  slot _ _ _ := none
  hasMeasure _ _ := false
  measure _ _ _ := none
  History := Unit
  refValid _ _ := true
  rowType _ _ _ := none
  rowTotal _ _ := false
  rowQuery _ := false
  rowValue _ _ _ _ := none
  constant _ := none
  Carried := Unit
  carries _ := []

/-- `never(e): 1 < 0`, which no value satisfies. -/
def never : TypeInvariant := .rel "never" "e" (.cmp .lt (.lit 64 false 1) (.lit 64 false 0))

def tSteps : T → List (PartStep T)
  | .arr => [.index .elem]
  | .elem => []

def tDeclares : T → List TypeInvariant
  | .arr => []
  | .elem => [never]

def inputs : CarryInputs base where
  steps := tSteps
  declares := tDeclares
  instances := [T.arr, T.elem]
  present _ _ := []

abbrev setting : RelSetting := inputs.setting

def act0 : ActId := ([], 0)

def elemPlace : Place := ⟨.binding act0 "a", []⟩

def store : Store := { roots := [(.binding act0 "a", .owned (.int 64 false 7))] }

/-- A frame whose root `r` holds a range reference to the elements `es`. -/
def frameOf (es : List Place) : RelFrame setting :=
  { entry := store, now := store, history := (),
    roots := [{ name := "r", root := .binding act0 "r", held := .range elemPlace es, ty := T.arr }] }

def t : Term := .deref (.name "r")

def c : Lifted base.Ty := { path := [(0, .index T.elem)], owner := T.elem, rank := 0, inv := never }

-- `arr` carries the one invariant, lifted to its element.
#guard (carried base inputs T.arr).length == 1
#guard ((carried base inputs T.arr).map Lifted.places) == [[0]]
-- The carrying read is defined, through the range reference.
#guard (match readAt setting (frameOf [elemPlace]) false t with
  | some (.through _ _, _, _) => true
  | _ => false)
-- At subscript 0 the read of the part is defined and the instance is false.
#guard Term.definedIn setting ((frameOf [elemPlace]).bind "#0" 0) (c.partTerm t)
#guard !Lifted.decideAt setting (frameOf [elemPlace]) t c [0]
-- The walk visits the element, and fails there; as first written it visited
-- no tuple and held.
#guard presentTuples setting inputs.present (frameOf [elemPlace]) t c == [[0]]
#guard !decideWalk setting inputs.present (frameOf [elemPlace]) t c
-- A range reference to no element: the walk visits nothing and holds.
#guard (presentTuples setting inputs.present (frameOf []) t c).isEmpty
#guard decideWalk setting inputs.present (frameOf []) t c

end InvariantCounter
