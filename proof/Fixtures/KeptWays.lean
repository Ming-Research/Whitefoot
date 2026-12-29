import Fixtures.ChapterSetting
import Fixtures.PreludeCallsTesting

/-!
# What a window's operations leave of the ways into it

`KeepsWays.returns` (`Whitefoot/DescribeStatements.lean`) says that a call
leaves a reference that is valid after it the way to its target. The operations
of a window change the words by which a subscript finds its slot [OP-10,
WIN-1]. Here each runs on the machine from a window whose elements wrap around
the end of its storage, where it may be one, and with each reference to an
element that the caller can hold. The events of the call then end the reference
(`ended`), or its offset still leads to its slot, by the setting the chapters
give, and each value above the slot has the tag it had.

`take_front` moves the start, so there the offsets lead to other slots. It
writes the whole window, which ends every reference into it: without that event
the references would stray, which the last check shows.
-/

namespace KeptWays

open Kernel Kernel.Prelude ChapterSettingCases PreludeCallsTesting

def u8T : Ty := .int 8 false
def ringT (n : Nat) : Ty := Ty.prelude "Ring" [u8T] [.lit n]
def slotsT (n : Nat) : Ty := Ty.prelude "Slots" [u8T] [.lit n]
def b (n : Nat) : Owned := .int 8 false (Int.ofNat n)

/-- A window of the capacity `cap` whose first element is in the slot `head`. -/
def held (cap head : Nat) (xs : List Nat) : Owned :=
  storage xs.length cap head ((List.range cap).map fun j => (xs[(j + cap - head) % cap]?).map b)

/-- The path to the element at an offset of a window. -/
def way (t : Ty) (w : Owned) (z : Nat) : Option Path :=
  (walkPath σ (at_ z) w (.owned t) [.index "z"]).map (·.1)

/-- Whether the values above a part have in `w'` the tags they have in `w`. -/
def tagsKept (w w' : Owned) (q : Path) : Bool :=
  (List.range q.length).all fun i => (w'.at? (q.take i)).bind Owned.tag? == (w.at? (q.take i)).bind Owned.tag?

/-- One operation: its name, its type arguments, the bindings with their types
before it, and its arguments. -/
structure Case where
  name : String
  types : List Ty
  roots : List (String × Ty × Owned)
  args : List (Actual PC)

/-- What a call does to each reference to an element of a window its caller
holds: whether an event of the call ends it, and whether its offset leads to
its slot still. None where the call has no execution. -/
def refs (c : Case) : Option (List (Bool × Bool)) := do
  let (_, m) ← exec c.name c.types (c.roots.map fun (x, _, w) => (x, w)) c.args
  -- The caller's own writes of its bindings come first.
  let events := (m.trace.toList.filter fun e =>
    match e.kind with
    | .access a => a.writes
    | _ => false).drop c.roots.length
  return c.roots.flatMap fun (x, t, w) => (List.range 8).filterMap fun z =>
    (way t w z).map fun q =>
      let at_ := (here x).below q
      let ended := events.any fun e => (invEvOf (fun _ => none) e).any fun ev => invalidates machineRel ev at_
      let there := match m.store.get? (here x) with
        | some (.owned w') => way t w' z == some q && tagsKept w w' q
        | _ => false
      (ended, there)

/-- Whether no reference strays: each is ended or leads to its slot. The first
number is how many references there are, the second how many are kept. -/
def kept (c : Case) : Option (Bool × Nat × Nat) :=
  (refs c).map fun rs => (rs.all fun r => r.1 || r.2, rs.length, (rs.filter fun r => !r.1).length)

def ring : String × Ty × Owned := ("w", ringT 4, held 4 2 [10, 20, 30])

-- The references an operation keeps: all where it only adds elements, those
-- below the split where it splits, and none where it moves the start or
-- removes an element.
#guard kept ⟨"place_back", [ringT 4, u8T], [ring], [borrow "w", value (b 9)]⟩ == some (true, 3, 3)
#guard kept ⟨"insert_at", [ringT 4, u8T], [ring], [borrow "w", value (word 1), value (b 9)]⟩ == some (true, 3, 3)
#guard kept ⟨"split_off", [ringT 4, slotsT 4], [ring, ("d", slotsT 4, held 4 0 [7])],
  [borrow "w", value (word 1), borrow "d"]⟩ == some (true, 4, 2)
-- The wrapped ring loses offsets 1 and 2. Offset 0 remains live.
#guard refs ⟨"split_off", [ringT 4, slotsT 4], [ring, ("d", slotsT 4, held 4 0 [7])],
  [borrow "w", value (word 1), borrow "d"]⟩ ==
    some [(false, true), (true, false), (true, false), (false, true)]
-- The two surviving physical slots of take_back still have invalid references.
#guard refs ⟨"take_back", [ringT 4, u8T], [ring], [borrow "w"]⟩ ==
  some [(true, true), (true, true), (true, false)]
#guard kept ⟨"append", [slotsT 4, ringT 4], [("d", slotsT 4, held 4 0 [7]), ring], [borrow "d", borrow "w"]⟩ ==
  some (true, 4, 1)
#guard kept ⟨"take_back", [ringT 4, u8T], [ring], [borrow "w"]⟩ == some (true, 3, 0)
#guard kept ⟨"remove_at", [ringT 4, u8T], [ring], [borrow "w", value (word 0)]⟩ == some (true, 3, 0)
#guard kept ⟨"place_front", [ringT 4, u8T], [ring], [borrow "w", value (b 9)]⟩ == some (true, 3, 0)
#guard kept ⟨"take_front", [ringT 4, u8T], [ring], [borrow "w"]⟩ == some (true, 3, 0)
-- Were the write of `take_front` to end nothing, no offset would lead to its slot.
#guard (refs ⟨"take_front", [ringT 4, u8T], [ring], [borrow "w"]⟩).map (·.map (·.2)) == some [false, false, false]

/-! ## A value whose variant is replaced

A write of the whole enum ends a reference into its payload and none to the
enum, whose way passes no part of it. -/

def shape : Ty := ownTy "Shape"
def rect : Owned := .agg false 1 (Parts.ofList (full [3, 4]))
def dot : Owned := .agg false 0 .nil
def width : SPath := [.payload "Rect" "width"]

def lead (w : Owned) (p : SPath) : Option Path := (walkPath σ noIdx w (.owned shape) p).map (·.1)

#guard lead rect width == some [0] && lead dot width == none
#guard invalidates machineRel (.write (here "e")) ((here "e").below [0])
-- The tag above the payload changes, and there is none above the enum.
#guard !tagsKept rect dot [0] && tagsKept rect dot []
#guard lead rect [] == lead dot [] && !invalidates machineRel (.write (here "e")) (here "e")

end KeptWays
