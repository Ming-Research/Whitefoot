import Fixtures.CallFormsTesting
import Fixtures.EdgesTaken

/-!
# The slots of a returned list across its calls (#2124)

`parts` returns the results of two calls and a part it moves, 6, 1 and a ticket
of 2 (`CallFormsTesting.twoParts`). The first call returns to phase 22 and the
second, whose argument is a held part, to phase 24. At each resumption the slots
of the values so far hold what the state there names, each its own. Another value
in the slot of the call that returned, or in that of the call before it, is
refused, and so are the slots at the point of a later stage.
-/

namespace ListCallSlots

open Kernel Fixture DeclaredPlaces CallFormsTesting

/-- What the arrivals of `parts` at these phases of the list come to: the phase,
the slots that hold something, and whether every slot of the stage does and
agrees with the state. -/
def arrivals (change : Held → Held := id) (as : Nat → Nat := id) : List (Nat × List String × Bool) :=
  (HiddenSlots.found DeclaredPlaces.params twoParts change (as := fun p => { p with phase := as p.phase })).filterMap
    fun a => if a.pos == [4] then some (a.phase, a.full, a.agree && a.full.length == a.slots.length) else none

/-- Another value where this one is held. -/
def swapped (n : Int) (h : Held) : Held :=
  if sameHeld (some h) (some (.owned (.int 8 false n))) then .owned (.int 8 false 9) else h

def expect (what : String) (found want : List (Nat × List String × Bool)) : IO Unit :=
  unless found == want do throw (IO.userError s!"{what}: {repr found}")

#eval expect "the slots of a list of calls" arrivals
  [(22, ["#list0"], true), (23, ["#list0"], true), (24, ["#list0", "#list1"], true),
    (25, ["#list0", "#list1"], true), (17, ["#list0", "#list1", "#list2"], true)]
#eval expect "another result of the first call" (arrivals (swapped 6))
  [(22, ["#list0"], false), (23, ["#list0"], false), (24, ["#list0", "#list1"], false),
    (25, ["#list0", "#list1"], false), (17, ["#list0", "#list1", "#list2"], false)]
#eval expect "another result of the second call" (arrivals (swapped 1))
  [(22, ["#list0"], true), (23, ["#list0"], true), (24, ["#list0", "#list1"], false),
    (25, ["#list0", "#list1"], false), (17, ["#list0", "#list1", "#list2"], false)]
#eval expect "a resumption two stages on" ((arrivals (as := fun n => if n == 22 then 24 else n)).take 1)
  [(24, ["#list0"], false)]

/-! ## The rows between the calls -/

def stage (from_ to_ : Nat) (full : List String) : EdgesTaken.Step :=
  { from_ := ([4], from_), to_ := ([4], to_), full, owed := 0, covered := true, places := true, state := true
    versions := true, slots := true }

-- The row that holds an operand of a later call, and the last item's two rows,
-- keep the slots of the calls before them. A holding row ends the owner whose
-- part it moved, and owes what is left of it.
#eval EdgesTaken.expect "holding an operand" (EdgesTaken.stepsOf DeclaredPlaces.params twoParts "parts" [4] 22)
  [some { stage 22 23 ["#list0"] with owed := 1 }]
#eval EdgesTaken.expect "holding the last item" (EdgesTaken.stepsOf DeclaredPlaces.params twoParts "parts" [4] 24)
  [some { stage 24 25 ["#list0", "#list1"] with owed := 1 }]
#eval EdgesTaken.expect "completing the last item" (EdgesTaken.stepsOf DeclaredPlaces.params twoParts "parts" [4] 25)
  [some (stage 25 17 ["#list0", "#list1", "#list2"])]
#eval EdgesTaken.expect "another earlier result while an operand is held"
  (EdgesTaken.stepsOf DeclaredPlaces.params twoParts "parts" [4] 22 (store := EdgesTaken.other "#list0"))
  [some { stage 22 23 ["#list0"] with owed := 1, slots := false }]
#eval EdgesTaken.expect "another earlier result when the last item completes"
  (EdgesTaken.stepsOf DeclaredPlaces.params twoParts "parts" [4] 25 (store := EdgesTaken.other "#list0"))
  [some { stage 25 17 ["#list0", "#list1", "#list2"] with slots := false }]

end ListCallSlots
