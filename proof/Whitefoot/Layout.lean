import Whitefoot.Numeric

/-!
# Where a window keeps its measures and slots (a parameter for TYPE-12, WIN-1)

A window's content is an ordinary value of L1's machine (`Owned`): its
length, its capacity, a ring's head and its slot storage are parts of it. The
type property table (TYPE-12, part L3) says which parts, and WIN-1 (part L4)
which slots the elements fill; until those parts are modeled, `WindowLayout`
is the parameter that says where they sit, and `View` is a window as the rows
see it: its elements in logical order, its capacity and its head. A paged
window's slots are its pages' slots in page order, the page-and-offset map
being WIN-1's.
-/

namespace Kernel

/-- Where a window content holds its measures and its slot storage: the path
of the length, of the capacity, of a ring's head when the shape has one, and
of the aggregate whose parts are the slots in storage order. -/
structure WindowLayout where
  len : Path
  cap : Path
  head : Option Path
  slots : Path
  deriving DecidableEq, Repr

/-- A window as the window rows see it. -/
structure View where
  elems : List Owned
  cap : Nat
  head : Nat
  deriving DecidableEq, Repr

namespace View

def len (v : View) : Nat := v.elems.length

/-- w[i], the element at logical index i. -/
def get? (v : View) (i : Nat) : Option Owned := v.elems[i]?

/-- The slots of the storage: slot j holds logical index (j - head) mod cap
when that index is below the length, and no value otherwise [WIN-1]. -/
def slots (v : View) : List (Option Owned) :=
  (List.range v.cap).map fun j => v.elems[(j + v.cap - v.head % (max v.cap 1)) % (max v.cap 1)]?

end View

/-- A measure word as a natural number. -/
def natAt? (w : Owned) (p : Path) : Option Nat :=
  match w.at? p with
  | some (.int _ _ z) => if 0 ≤ z then some z.toNat else none
  | _ => none

/-- A u64 holding n. -/
def u64 (n : Nat) : Owned := .int 64 false n

namespace WindowLayout

/-- The window a content holds, when its measures and slots are well formed
(WIN-1): the length is at most the capacity, the storage has one slot for each
unit of capacity, and exactly the `len` slots from the head on, modulo the
capacity, hold values. -/
def view (L : WindowLayout) (w : Owned) : Option View := do
  let n ← natAt? w L.len
  let c ← natAt? w L.cap
  let h ← match L.head with
    | some p => natAt? w p
    | none => some 0
  let ss ← match w.at? L.slots with
    | some (.agg _ _ ps) => some ps.toList
    | _ => none
  if decide (n ≤ c) && ss.length == c && (c == 0 || decide (h < c)) then
    let idx := fun k => (h + k) % (max c 1)
    let elems := (List.range n).filterMap fun k => (ss[idx k]?).join
    let filled := ((List.range c).filter fun j => (ss[j]?).join.isSome).length
    if elems.length == n && filled == n then some ⟨elems, c, h⟩ else none
  else none

/-- The content holding a window: `w` with its measures and slots replaced. -/
def store (L : WindowLayout) (w : Owned) (v : View) : Option Owned := do
  let w ← w.setAt L.len (some (u64 v.len))
  let w ← w.setAt L.cap (some (u64 v.cap))
  let w ← match L.head with
    | some p => w.setAt p (some (u64 v.head))
    | none => some w
  match w.at? L.slots with
  | some (.agg heap tag _) => w.setAt L.slots (some (.agg heap tag (Parts.ofList v.slots)))
  | _ => none

/-- Whether a content is a well-formed window (WIN-1). -/
def WellFormed (L : WindowLayout) (w : Owned) : Prop := (L.view w).isSome

end WindowLayout

end Kernel
