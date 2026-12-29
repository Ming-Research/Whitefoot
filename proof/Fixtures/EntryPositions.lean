import Fixtures.ComparedCalls

/-!
# A position of a requirement that has no value at the entry

The requirement `forall above(k in 0_u64..b^.len): k <= a^[b^[0_u64]]`. EFF-5
keeps the position `b^[0_u64]`, which depends on no bound variable and lies in a
requirement. A read in a range clause's conclusion owes no definedness: where its
subscript selects no slot, the conclusion states nothing [REL-4]. So a call may
pass an empty `b`. The requirement holds there and the position has no value: no
element of `a` is read at it, and the states' comparison finds nothing of the
element to compare. The range may bind a value even so (`bound`), so a false guard
is not the only case. What the read keeps of `a` itself is compared as before
(`aliased`). A parameter's own name has a value at every call, and one without a
value is refused (`named`).
-/

namespace EntryPositions

open Kernel Probe.Calls RelProbe StateProbe
open ComparedCalls (windows window held)

abbrev setting (writes : List (String × RowRegion) := []) : StateSetting := windows [] writes

def element (x : String) (i : Term) : Term := .index (deref x) i

/-- The position the requirement reads `a` at. -/
def position : Term := element "b" (lit 0)

/-- The requirement whose range ends at `hi` and which reads `a` at `i`. -/
def requirement (hi : Term) (i : Term := position) : Stated :=
  .range { name := "above", binders := [{ var := "k", lo := lit 0, hi }], guards := [],
           concl := [.cmp .le (.name "k") (element "a" i)] }

/-- The range binds nothing where `b` is empty. -/
def guarded : Stated := requirement (.measure (deref "b") "len")

/-- The range binds `0` at every call. -/
def bound : Stated := requirement (lit 1)

def sig (r : Stated) (writes : List (String × RowRegion) := []) : EntrySig (setting writes) :=
  { fn := "pick", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64)] },
    contract := { params := ["a", "b", "i"], result := "out", requires := [r], ensures := [] } }

/-- `w` is a window of three elements, and `v` one of these. -/
def store (b : List Int) : Store :=
  storeOf [("w", held 3 0 [some 7, some 8, some 9]), ("v", held b.length 0 (b.map some ++ [none]))]

/-- `a` at one window, `b` at another, and the held value of `i`. -/
def params (a : String := "w") (i : Held := o 1) : List (RootEntry setting.toRelSetting) :=
  [("a", T.ref window, .ref (pl a)), ("b", T.ref window, .ref (pl "v")), ("i", u64, i)].map fun (x, ty, h) =>
    { name := x, root := rootOf x, held := h, ty }

def frame (b : List Int) : RelFrame setting.toRelSetting :=
  { entry := store b, now := store b, history := [rootOf "a", rootOf "b", rootOf "i"], roots := params }

/-- Whether each of the requirement's reads through `a` keeps the position. -/
def kept (r : Stated) : Bool :=
  let d := formalReads setting (sig r) "a"
  !d.requirements.isEmpty && d.requirements.all fun u => u.keepPosition setting d true position

/-- The step a position gives at the entry. -/
def stepOf (b : List Int) (t : Term) : ObservationStep := keptStep (evalInt setting.toRelSetting (frame b)) t

#guard (sig guarded).formed && (sig bound).formed
#guard kept guarded && kept bound

-- The position has the value `2` and names an element of `a`.
#guard decideStated setting.toRelSetting (frame [2]) guarded
#guard (evalInt setting.toRelSetting (frame [2]) position) == some 2
#guard match stepOf [2] position with | .index 2 => true | _ => false
#guard comparedApart setting (sig guarded) (store [2]) params

-- Each requirement holds of an empty `b`, the position has no value, and the
-- states' comparison accepts the entry.
#guard decideStated setting.toRelSetting (frame []) guarded
#guard decideStated setting.toRelSetting (frame []) bound
#guard (evalInt setting.toRelSetting (frame []) position).isNone
#guard match stepOf [] position with | .index z => z < 0 | _ => false
#guard comparedApart setting (sig guarded) (store []) params
#guard comparedApart setting (sig bound) (store []) params

/-- The callee replaces the whole of `b`. -/
def replaces : List (String × RowRegion) := [("b", { path := [] })]

-- `aliased`: the read through `a` keeps `a` itself in the comparison, so writing
-- the window through `b` is refused where both parameters name it, and only there.
#guard comparedApart (setting replaces) (sig bound replaces) (store []) params
#guard !comparedApart (setting replaces) (sig bound replaces) (store []) (params "v")

-- `named`: the position `i` of `a^[i]`, with its value and with none.
#guard comparedApart setting (sig (requirement (lit 1) (.name "i"))) (store []) params
#guard !comparedApart setting (sig (requirement (lit 1) (.name "i"))) (store [])
  (params "w" (.owned (.agg false 0 (Parts.ofList []))))

end EntryPositions
