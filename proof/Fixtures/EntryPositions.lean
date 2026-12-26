import Fixtures.ComparedCalls

/-!
# A position of a requirement that has no value at the entry

The requirement `forall above(k in 0_u64..b^.len): k <= a^[b^[0_u64]]`. EFF-5
keeps the position `b^[0_u64]`, which depends on no bound variable and lies in a
requirement. A read in a range clause's conclusion owes no definedness: where its
subscript selects no slot, the conclusion states nothing [REL-4]. So a call may
pass an empty `b`. The requirement holds there and the position has no value.
-/

namespace EntryPositions

open Kernel Probe.Calls RelProbe StateProbe
open ComparedCalls (windows window held)

abbrev setting : StateSetting := windows [] []

def element (x : String) (i : Term) : Term := .index (deref x) i

/-- The position the requirement reads `a` at. -/
def position : Term := element "b" (lit 0)

def requirement : Stated :=
  .range { name := "above", binders := [{ var := "k", lo := lit 0, hi := .measure (deref "b") "len" }], guards := [],
           concl := [.cmp .le (.name "k") (element "a" position)] }

def sig : EntrySig setting :=
  { fn := "pick", params := [("a", T.ref window, true), ("b", T.ref window, true)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window)] },
    contract := { params := ["a", "b"], result := "out", requires := [requirement], ensures := [] } }

/-- `a` is a window of three elements, and `b` one of these. -/
def store (b : List Int) : Store :=
  storeOf [("w", held 3 0 [some 7, some 8, some 9]), ("v", held b.length 0 (b.map some ++ [none]))]

def params : List (RootEntry setting.toRelSetting) :=
  [("a", "w"), ("b", "v")].map fun (x, at_) =>
    { name := x, root := rootOf x, held := .ref (pl at_), ty := T.ref window }

def frame (b : List Int) : RelFrame setting.toRelSetting :=
  { entry := store b, now := store b, history := [rootOf "a", rootOf "b"], roots := params }

/-- What the requirement's reads through `a` keep of the position. -/
def kept : Bool :=
  let d := formalReads setting sig "a"
  !d.requirements.isEmpty && d.requirements.all fun u => u.keepPosition setting d true position

#guard sig.formed
#guard kept

#guard decideStated setting.toRelSetting (frame [2]) requirement
#guard (evalInt setting.toRelSetting (frame [2]) position) == some 2
#guard comparedApart setting sig (store [2]) params

-- The requirement holds of an empty `b` and nothing is written, and the states'
-- comparison refuses the entry: it takes the position that has no value for a
-- part of the wrong type.
#guard decideStated setting.toRelSetting (frame []) requirement
#guard (evalInt setting.toRelSetting (frame []) position).isNone
#guard (comparisonParts setting sig (store []) params).isNone
#guard !comparedApart setting sig (store []) params

end EntryPositions
