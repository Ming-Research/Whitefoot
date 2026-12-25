import Fixtures.DerivedObligationsTesting
import Fixtures.PartialWrites

/-!
# What the derivation keeps of an entering value at a loop's header [STATE-5]

A header's version holds the entering content but at the places a step of the
loop may change. An obligation about any other place follows from the entering
facts by DER-1 steps 1 and 2. Beside each obligation that does is one about a
changed place, which must not be derived.
-/

namespace HeaderFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (lt at_)
open DerivedObligationsTesting (derived eq lo hi)

/-- The header of a loop that changes the places `writes`. -/
def headed (st : St) (writes : List (String × ChangedPlace)) : St :=
  header stSetting (fun _ _ => false) st { name := "L", writes }

/-! ## A field beside a changed one

`w.lo == 6, w.hi == 7` on entering. -/

namespace Fields

def before : St := stateAtEntry stSetting (sig [("w", .pair, false)] [.rel (eq (lo (n "w")) (lit 6)), .rel (eq (hi (n "w")) (lit 7))])
def after (c : ChangedPlace) : St := headed before [("w", c)]

#guard derived (after { path := [.field "lo"] }) (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived (after { path := [.field "lo"] }) (.rel (eq (hi (n "w")) (lit 6)))
#guard !derived (after { path := [.field "lo"] }) (.rel (eq (lo (n "w")) (lit 6)))
-- Two changed places, and no place but the third field left.
#guard !derived (headed before [("w", { path := [.field "lo"] }), ("w", { path := [.field "hi"] })])
  (.rel (eq (hi (n "w")) (lit 7)))
-- The whole root.
#guard !derived (after { path := [] }) (.rel (eq (hi (n "w")) (lit 7)))
-- A length changed below an unknown tail is a word of no pair.
#guard derived (after { path := [], word := some "len", above := some [] }) (.rel (eq (hi (n "w")) (lit 7)))
-- Any value at or below the root.
#guard !derived (after { path := [], above := some [] }) (.rel (eq (hi (n "w")) (lit 7)))

end Fields

/-! ## A field of every element

`i < len(ws), ws[i].lo == 6, ws[i].hi == 7, len(ws) == 9` on entering, with `j`
below the length too. A changed subscript stands for any offset, so no fact
about `i` and `j` tells two of them apart. -/

namespace Elements

def before : St := stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false)]
  [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))), .rel (.cmp .ne (n "i") (n "j")),
   .rel (eq (lo (at_ "ws" "i")) (lit 6)), .rel (eq (hi (at_ "ws" "i")) (lit 7)), .rel (eq (len (n "ws")) (lit 9))])
def after (c : ChangedPlace) : St := headed before [("ws", c)]
def low : Stated := .rel (eq (lo (at_ "ws" "i")) (lit 6))
def high : Stated := .rel (eq (hi (at_ "ws" "i")) (lit 7))
def length : Stated := .rel (eq (len (n "ws")) (lit 9))

#guard derived (after { path := [.index "*", .field "lo"] }) high
#guard derived (after { path := [.index "*", .field "lo"] }) length
#guard !derived (after { path := [.index "*", .field "lo"] }) low
#guard !derived (after { path := [.index "j", .field "lo"] }) low
-- Whole elements: the length stays.
#guard derived (after { path := [.index "*"] }) length
#guard !derived (after { path := [.index "*"] }) high
-- The same field below an unknown tail, from the root and from the elements on.
#guard [[], [.index "*"]].all fun R =>
  let st := after { path := [.field "lo"], above := some R }
  derived st high && derived st length && !derived st low
-- The length is what a subscript is looked up by.
#guard !derived (after { path := [], word := some "len" }) length
#guard !derived (after { path := [], word := some "len" }) high
#guard !derived (after { path := [], word := some "len", above := some [] }) high

end Elements

/-! ## `tests/programs/heap_run.wf`

The loop calls `place_back(window: &built.inner, ..)`, which changes the
window's length and elements and keeps its capacity [OP-17]. The call needs
`len < cap`, which follows from the loop's invariant `len == at` and from the
capacity of 4 the cell was made with. -/

#eval show IO Unit from do
  let text ← IO.FS.readFile "../tests/programs/heap_run.wf"
  let some src := PartialWrites.sourceOf text | throw (IO.userError "heap_run.wf has no source here")
  let c := Kernel.srcCode PartialWrites.prm (PartialWrites.sp src) src
  let word (m : String) : Term := .measure (.field (n "built") "inner") m
  let room : Stated := .rel (lt (word "len") (word "cap"))
  let is (m : String) (k : Int) : Stated := .rel (eq (word m) (lit k))
  let bodies := (statesOf c PartialWrites.derives).filter fun (p, _) =>
    p.fn == "main" && p.pos == [1, 0, 0] && p.phase == 0 && p.tag == ""
  let bad := bodies.flatMap fun (_, st) =>
    (if derived st (is "cap" 4) then [] else ["the capacity 4 is not derived"]) ++
    (if derived st room then [] else ["len < cap is not derived"]) ++
    (if derived st (is "cap" 5) then ["the capacity 5 is derived"] else []) ++
    (if derived st (is "len" 0) then ["the length 0 is derived"] else [])
  unless bodies.length == 1 && bad.isEmpty do
    throw (IO.userError s!"the body of heap_run.wf, {bodies.length} states: {bad}")

end HeaderFactsTesting
