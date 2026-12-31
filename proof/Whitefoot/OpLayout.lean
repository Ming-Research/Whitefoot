module

public import Whitefoot.Numeric
public import Whitefoot.TypeCells

/-!
# Where a window keeps its measures and slots (TYPE-12, WIN-1)

A window's content is an ordinary value of the machine (`Owned`): its length,
its capacity, a ring's head and its slot storage are parts of it, or, for a
form of constant capacity, its capacity is the form's const argument.
`WindowLayout` says where they sit, one for each window type (`Layouts`), and
`View` is a window as the window rows see it: its elements in logical order,
its capacity and its head. The rows and the statements about them take any
layout; the machine's is part L4's (`Layout` in `Value.lean`), which
`WindowLayout.machine` gives: `len`, `cap` and `head` as the content's parts
0, 1 and 2, and the slots as its part 3. A paged window's slots are its
pages' slots in page order, the page-and-offset map being WIN-1's.
-/

@[expose] public section


namespace Kernel

/-- Where a window's capacity is: a part of its content, or the constant
capacity its form writes. -/
inductive CapAt where
  | path (p : Path)
  | const (n : Nat)
  deriving DecidableEq, Repr

/-- Where a window content holds its measures and its slot storage: the path
of the length, where the capacity is, the path of a ring's head when the shape
has one, and the path of the aggregate whose parts are the slots in storage
order. -/
structure WindowLayout where
  len : Path
  cap : CapAt
  head : Option Path
  slots : Path
  deriving DecidableEq, Repr

/-- The layout of each window type, `none` for a type that is no window. -/
abbrev Layouts := Ty → Option WindowLayout

-- spec WIN-1 a625e3ddc04d3723
/-- The machine's layout of a window content, part L4's (`Layout`): `len` the
runtime number stored as part 0, `cap` part 1 and the slots part 3; a ring's
`head` is part 2, and a shape with no head stores 0 there, which no row reads
or writes. -/
def WindowLayout.machine (ring : Bool) : WindowLayout :=
  { len := [Layout.len], cap := .path [Layout.cap], head := if ring then some [Layout.head] else none,
    slots := [Layout.slots] }

/-- A window as the window rows see it. -/
structure View where
  elems : List Owned
  cap : Nat
  head : Nat
  deriving DecidableEq

namespace View

/-- len(w). -/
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

namespace WindowLayout

/-- The capacity a content holds. -/
def capOf (L : WindowLayout) (w : Owned) : Option Nat :=
  match L.cap with
  | .path p => natAt? w p
  | .const n => some n

/-- The window a content holds, when its measures and slots are well formed
(WIN-1): the length is at most the capacity, the storage has one slot for each
unit of capacity, the head is a slot or zero, so that it is at most the capacity
and zero at capacity zero, and exactly the `len` slots from the head on, modulo the
capacity, hold values. -/
def view (L : WindowLayout) (w : Owned) : Option View := do
  let n ← natAt? w L.len
  let c ← L.capOf w
  let h ← match L.head with
    | some p => natAt? w p
    | none => some 0
  let ss ← match w.at? L.slots with
    | some (.agg _ _ ps) => some ps.toList
    | _ => none
  if decide (n ≤ c) && ss.length == c && (h == 0 || decide (h < c)) then
    let idx := fun k => (h + k) % (max c 1)
    let elems := (List.range n).filterMap fun k => (ss[idx k]?).join
    let filled := ((List.range c).filter fun j => (ss[j]?).join.isSome).length
    if elems.length == n && filled == n then some ⟨elems, c, h⟩ else none
  else none

/-- The content holding a window: `w` with its measures and slots replaced. A
constant capacity is the form's, so only a window of that capacity is held. -/
def store (L : WindowLayout) (w : Owned) (v : View) : Option Owned := do
  let w ← w.setAt L.len (some (u64V v.len))
  let w ← match L.cap with
    | .path p => w.setAt p (some (u64V v.cap))
    | .const n => if n == v.cap then some w else none
  let w ← match L.head with
    | some p => w.setAt p (some (u64V v.head))
    | none => some w
  match w.at? L.slots with
  | some (.agg heap tag _) =>
    if L.slots.isEmpty then some (.agg heap tag (Parts.ofList v.slots))
    else w.setAt L.slots (some (.agg heap tag (Parts.ofList v.slots)))
  | _ => none

/-- Whether a content is a well-formed window (WIN-1). -/
def WellFormed (L : WindowLayout) (w : Owned) : Prop := (L.view w).isSome

/-- A measure of a window content: `len`, `cap` and, for a shape with a head,
`head` [TYPE-12]. -/
def measure (L : WindowLayout) (w : Owned) (m : String) : Option Int :=
  match L.view w, m with
  | some v, "len" => some v.len
  | some v, "cap" => some v.cap
  | some v, "head" => if L.head.isSome then some v.head else none
  | _, _ => none

end WindowLayout

end Kernel
