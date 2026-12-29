import Whitefoot.Statements
import Whitefoot.Scalars

/-!
# The cells of the type property table that chapter 7 reads (TYPE-12)

Chapter 7 reads a type only through its row of the type property table: its
two capabilities, the types of its owned parts, whether it is a window, its
subscript cell, its reference-origin column and its release cell. Part L3
models the table; this part takes the cells it reads as a parameter,
`TypeCells`, over any description of types, so that every judgment here holds
for every table L3 gives.

The model lays out a storage value in one way, `Layout`: the descriptor words
`len`, `cap` and `head` as parts 0, 1 and 2, and the slots as part 3, a node of
`cap` parts. A storage type with no window stores `cap = len` and `head = 0`,
except a run of segments: its `len` counts its segments, its `cap` is its
element total, every slot holds an element, and its boundaries follow the
slots as part 4, an aggregate of words [OP-13].
The operation table (part L5) states how its operations change these words,
reading a window content through this layout (`WindowLayout.machine`).
-/

namespace Kernel

/-- What the reference-origin column of a type's row gives a range step over
it [REF-4]: a contiguous range, or the run kind of paged storage. -/
inductive RangeKind where
  | contiguous
  | run
  deriving DecidableEq, Repr

/-- The subscript cell of a type's row [TYPE-12]: whether distinct logical
offsets select distinct slots (`injective`), whether the slot an offset selects
depends on the stored `head` and `cap` (`reads`), and the slot itself, from
`head`, `cap` and the logical offset. -/
structure Subscript where
  injective : Bool
  reads : Bool
  slot : Nat → Nat → Nat → Nat

/-- The Drop cell [TYPE-12] with the declaration test retained. A declaration
that removes drop takes precedence even if an owned part also lacks drop. -/
inductive DropStatus where
  | allowed
  | declaredNodrop
  | unavailable
  deriving DecidableEq, Repr

/-- The cells of a type's row that chapter 7 reads, over a description of
types `Ty`. `fields` are a struct's field types in declaration order and
`variants` an enum's payload field types for each variant. `elem` is a
storage shape's element type or the entry type reached through a map
or its entries view. For owned elements, `canHoldElements` says whether
the type's capacity permits any to be present. `window` says whether the
row gives both `len` and `cap` [WIN-1]. `handle` says whether a value of
the type names an object whose state is a root of its own [OWN-15].
`primitive` says whether a place of the type has no place under it [TYPE-1].
`releaseAction` says whether the type's own release ends a handle or frees
an allocation [STOR-3], or a parameter may owe a release [TYPE-12]. `word` is the type of a descriptor
word. `segmentExtent` gives, from a run of segments' value, the logical offsets
from boundary `i` to boundary `i + 1` [OP-4], and `segmented` says whether the
type is such a run, whose Subscript value is `segment offset`, so that a segment
index and the selector `all` go over it [REF-4]; a type is paged, so that a page
selection goes over it, where its `pageSize` is positive. `object` is
the kind of object a handle of the type names, with the type of its state or
value, and `none` for a type that names no object [SHARE-1, PRE-1]. -/
structure TypeCells (Ty : Type) where
  copy : Ty → Bool
  dropStatus : Ty → DropStatus
  fields : Ty → List Ty
  variants : Ty → List (List Ty)
  elem : Ty → Option Ty
  window : Ty → Bool
  subscript : Ty → Subscript
  rangeKind : Ty → Option RangeKind
  pageSize : Ty → Nat
  segmentExtent : Ty → Owned → Nat → Option (Nat × Nat)
  segmented : Ty → Bool
  handle : Ty → Bool
  primitive : Ty → Bool
  /-- Whether a scalar is a value of a primitive type: an integer of its
  width, signedness and range, a float of its format, or `unit` [TYPE-1]. It
  has no default, so a table cannot leave the check out. -/
  scalar : Ty → Owned → Bool
  releaseAction : Ty → Bool
  word : Ty
  /-- The const argument that a type's `len` or `cap` equals in every state,
  and none for a type whose storage has no constant measure [TYPE-12]. Like
  `scalar`, it and `noValue` have no default. -/
  size : Ty → Option Nat
  /-- Whether a type has no value of its own: the run a reference to elements
  names, whose elements are the storage's, and an enum without variants, whose
  `fields` and `variants` are those of a struct without fields, which has one. -/
  noValue : Ty → Bool
  object : Ty → Option (ObjKind × Ty) := fun _ => none
  canHoldElements : Ty → Bool := fun _ => true
  /-- A map owns its keyed slots. An Entries reference reaches the slots of
  the map it was formed from without owning them. -/
  keyed : Ty → Bool := fun _ => false
  /-- A Box owns its content in a cell [TYPE-12]. An abstract type can owe
  a release without being known to own a cell. -/
  cell : Ty → Bool := fun _ => false
  keySet : Ty → Bool := fun _ => false
  entryView : Ty → Option Ty := fun _ => none
  /-- The order in which a release takes the values of a map's entries, an
  input of the execution (`Prelude.MapInputs.releases`) that linking puts
  here. Every statement about release walks holds for each such order. -/
  entryOrder : EntryOrder := {}
  /-- A handle through which the object's state is only read [SHARE-1]. -/
  readOnly : Ty → Bool := fun _ => false
  /-- Whether a reference to the type names a run of elements, whose length
  the reference holds and no place does [REF-4]. Realization lists no read of
  that length (`lengthOmitted`), so a type set here whose reference holds one
  place, such as an array, would let a step leave out the read of its `len`
  word; one left unset would leave a program that reads the length outside
  the statements of part L4. -/
  run : Ty → Bool := fun _ => false

/-- The state type of the shared object a handle of the type names, and `none`
for a type that names no shared object [SHARE-1]: the type of the place an
atomic statement's binding names [SHARE-2]. -/
def TypeCells.state {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Option Ty :=
  match tc.object t with
  | some (.shared, u) => some u
  | _ => none

/-- A handle type with a state type names a shared object of that type. -/
theorem TypeCells.object_of_state {Ty : Type} {tc : TypeCells Ty} {t u : Ty} (state : tc.state t = some u) :
    tc.object t = some (.shared, u) := by
  unfold TypeCells.state at state
  split at state
  · rename_i found
    rw [found, Option.some.inj state]
  · cases state

/-- Whether the type is a one-word cell's handle type [SHARE-3]. -/
def TypeCells.namesWord {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Bool :=
  tc.handle t && (tc.object t).any (·.1 == .word)

/-- A handle type's state type is its object's type. -/
theorem TypeCells.state_type {Ty : Type} {tc : TypeCells Ty} {t u v : Ty} (object : (tc.object t).map (·.2) = some u)
    (state : tc.state t = some v) : v = u := by
  unfold TypeCells.state at state
  split at state
  · rename_i w found
    rw [found] at object
    exact (Option.some.inj state).symm.trans (Option.some.inj object)
  · cases state

/-- A type with a state type names shared objects of that type. -/
theorem TypeCells.object_of_state {Ty : Type} {tc : TypeCells Ty} {t u : Ty} (state : tc.state t = some u) :
    tc.object t = some (.shared, u) := by
  unfold TypeCells.state at state
  split at state
  · rename_i v found
    rw [found, Option.some.inj state]
  · cases state

def TypeCells.drop {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Bool :=
  tc.dropStatus t == .allowed

def TypeCells.declaredNodrop {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Bool :=
  tc.dropStatus t == .declaredNodrop

theorem TypeCells.declaredNodrop_excludes_drop {Ty : Type} (tc : TypeCells Ty) (t : Ty) :
    tc.declaredNodrop t = true → tc.drop t = false := by
  unfold TypeCells.declaredNodrop TypeCells.drop
  cases tc.dropStatus t <;> decide

/-- Whether part `i` of a storage of type `t` holds the boundaries of a run of
segments [OP-13], which a map's storage never has. -/
def TypeCells.boundsPart {Ty : Type} (tc : TypeCells Ty) (t : Ty) (i : Nat) : Bool :=
  tc.segmented t && !tc.keyed t && i == Layout.bounds

/-- The element total of a run of segments: its `cap` word, part 1, which
counts the elements of its run apart from the segment count its `len` holds
[OP-13]. -/
def storedTotal : Owned → Option Nat
  | .agg _ _ (.full _ (.full (.int _ _ n) _)) => some n.toNat
  | _ => none

/-- The end of the logical offsets whose slots hold a storage's elements: its
`len`, or the element total `cap` of a run of segments, whose `len` counts
segments and whose every slot holds an element [WIN-1, OP-13]. -/
def filledEnd {Ty : Type} (tc : TypeCells Ty) (t : Ty) (len cap : Nat) : Nat :=
  if tc.segmented t then cap else len

namespace L3

/-- Logical element offsets of segment i [OP-13]. A zero length still
occupies one position in the list. -/
def extent : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | n :: _, 0 => some (0, n)
  | n :: ns, i + 1 => (extent ns i).map fun (a, b) => (n + a, n + b)

/-- OP-13 fixes boundaries independently of the elements. Hide the slot
part before reading lengths, so an edit below it cannot change the
reader's input. A value without that part already exposes no slots. -/
def segmentMetadata (v : Owned) : Owned :=
  (v.setAt [Layout.slots] none).getD v

/-- The numbers parts of integer words hold. -/
def wordsOf : Parts → Option (List Nat)
  | .nil => some []
  | .full (.int _ _ z) rest => (wordsOf rest).map (z.toNat :: ·)
  | _ => none

/-- Read the boundaries only when they account for the whole element run. -/
def checkedExtent (lengths : Owned → Option (List Nat)) (v : Owned) (i : Nat) :
    Option (Nat × Nat) := do
  let ns ← lengths (segmentMetadata v)
  let total ← storedTotal v
  if ns.sum == total then extent ns i else none

end L3

variable {Ty : Type}

-- spec OWN-15 658d358f0d396390
-- spec OWN-15 30bfaafc3b80d927
/-- The types the steps below a place of type `t` select, one step down: a
struct's fields, every variant's payload fields, a storage shape's element
type or a map's entry type. A handle's type selects none: the step to the object's state reaches a
root of its own [EXEC-2], so no handle owns the value its object holds. A
captured Entries view owns none of the map slots its offsets reach.
The owned parts of a type are it and, at any depth, these. -/
def ownedPartTypes (tc : TypeCells Ty) (t : Ty) : List Ty :=
  if tc.handle t || (tc.entryView t).isSome then []
  else tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList

-- spec OWN-15 f4e549bd2ffe55c5
/-- Whether `u` is a proper owned part type of `t`, reached within `n` steps
down: an owned part other than `t` itself. -/
def properPartWithin (tc : TypeCells Ty) [DecidableEq Ty] : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, t, u => (ownedPartTypes tc t).any fun v => v == u || properPartWithin tc n v u

end Kernel
