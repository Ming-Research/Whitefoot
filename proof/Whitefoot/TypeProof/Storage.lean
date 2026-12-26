import Whitefoot.TypeProof.Domains
import Whitefoot.Realizes
import Whitefoot.OpJudgments
import Whitefoot.OpLayout

/-! # The chapter 7 cells and segmented construction

LawfulCells reads the slot, range, page and segment projections and
requires primitive types and handles to be disjoint and a window's slot map
to be injective.
The reader of the lengths is independent of the proof of bounds. The
construction obligation also requires successful selection in the store.
-/

namespace Kernel

/- The ownership analysis takes a decidable equality on its type
parameter. Use the equality of the actual type inventory, including
nested applications and their written const and function arguments. -/
mutual
theorem Ty.beq_iff (t u : Ty) : Ty.beq t u = true ↔ t = u := by
  cases t with
  | named d ts cs fs =>
    cases u with
    | named d' us cs' gs => simp [Ty.beq, Ty.beqList_iff ts us, FnTy.beqList_iff fs gs, and_assoc]
    | _ => simp [Ty.beq]
  | run p e =>
    cases u with
    | run q f => simp [Ty.beq, Ty.beq_iff e f]
    | _ => simp [Ty.beq]
  | _ => cases u <;> simp [Ty.beq]

theorem Ty.beqList_iff (ts us : List Ty) : Ty.beqList ts us = true ↔ ts = us := by
  cases ts with
  | nil => cases us <;> simp [Ty.beqList]
  | cons t ts =>
    cases us with
    | nil => simp [Ty.beqList]
    | cons u us => simp [Ty.beqList, Ty.beq_iff t u, Ty.beqList_iff ts us]

theorem FnTy.beq_iff (f g : FnTy) : FnTy.beq f g = true ↔ f = g := by
  cases f with
  | param k => cases g <;> simp [FnTy.beq]
  | fn r ts cs fs =>
    cases g with
    | param k => simp [FnTy.beq]
    | fn r' us cs' gs => simp [FnTy.beq, Ty.beqList_iff ts us, FnTy.beqList_iff fs gs, and_assoc]

theorem FnTy.beqList_iff (fs gs : List FnTy) : FnTy.beqList fs gs = true ↔ fs = gs := by
  cases fs with
  | nil => cases gs <;> simp [FnTy.beqList]
  | cons f fs =>
    cases gs with
    | nil => simp [FnTy.beqList]
    | cons g gs => simp [FnTy.beqList, FnTy.beq_iff f g, FnTy.beqList_iff fs gs]
end

def Ty.decEq : DecidableEq Ty := fun t u =>
  if h : t.beq u = true then isTrue ((Ty.beq_iff t u).mp h)
  else isFalse fun e => h ((Ty.beq_iff t u).mpr e)

def ExtentBounds : Prop :=
  ∀ lengths v i a b, L3.checkedExtent lengths v i = some (a, b) →
    ∃ n, storedTotal v = some n ∧ a ≤ b ∧ b ≤ n

namespace L3

def slotCell (row : TypeRow) : Subscript :=
  let ring := row.measures.contains .headBounded
  { injective := row.subscript.contains .injective
    reads := ring
    slot := fun h c => if ring then slotOf (some h) (some c) else slotOf none none }

def payloadTypes (inv : Inventory) (t : Ty) : List (List Ty) :=
  match (rowOf inv t).parts, inv.declOf t, t with
  | .fieldsOwned, some d, .named id ts cs fs
  | .payloadFieldsOwned, some d, .named id ts cs fs =>
    (d.variantsByTag id).map fun v => v.fields.map fun f => f.ty.subst ts cs fs
  | _, _, _ => []

/-- The types no place selects a part of: the primitives, and an enum its
declaration gives no variant, which has no value [TYPE-1, GRAM-4]. The second
is one here since a type with no payload variants reads as a struct in the
cells, and a struct with no fields has a value. -/
def rowPrimitive (inv : Inventory) : Ty → Bool
  | .int .. | .float _ | .unit => true
  | t => (rowOf inv t).parts == .payloadFieldsOwned && (payloadTypes inv t).isEmpty

/-- The values of a primitive type [TYPE-1], decided: those `HasType` gives it
(`scalarOf_iff`, `CellTypes.lean`). -/
def scalarOf : Ty → Owned → Bool
  | .int bits signed, v => v.isInt bits signed
  | .float bits, .float b x =>
    b == bits && [FloatFmt.f32, FloatFmt.f64].any fun f => f.width == bits && isFloatValue f x
  | .unit, v => v.isUnit
  | _, _ => false

def rowHandle (inv : Inventory) (t : Ty) : Bool :=
  (rowOf inv t).release == .handle

def rowRange (inv : Inventory) (t : Ty) : Option RangeKind :=
  match (rowOf inv t).origin with
  | .range => some .contiguous
  | .run => some .run
  | .noOrigin => none

/-- A row that gives both `len` and `cap` is a window's [WIN-1]. -/
def rowWindow (r : TypeRow) : Bool :=
  r.measures.any fun c => c == .capExact || c == .capConstant

/-- Project every cell constrained by LawfulCells. Only a row with the
page subscript admits a page selection. -/
def rowCells (inv : Inventory) (page : Ty → Nat) (lengths : Owned → Option (List Nat))
    (rest : TypeCells Ty) : TypeCells Ty :=
  { rest with
    primitive := rowPrimitive inv
    scalar := scalarOf
    keySet := fun t => (rowOf inv t).measures.contains .bytesBounded
    handle := rowHandle inv
    word := Ty.u64
    window := fun t => rowWindow (rowOf inv t)
    subscript := fun t => slotCell (rowOf inv t)
    rangeKind := rowRange inv
    pageSize := fun t => if (rowOf inv t).subscript.contains .page then page t else 0
    segmented := fun t => (rowOf inv t).subscript.contains .segmentOffset
    segmentExtent := fun _ => checkedExtent lengths }

def pageFor (inv : Inventory) (t : Ty) : Nat :=
  match (elementType inv t).bind (layoutOf inv) with
  | some pair => pageLength (strideCeiling pair)
  | none => 0

def fieldTypes (inv : Inventory) (t : Ty) : List Ty :=
  match (rowOf inv t).parts, inv.declOf t, t with
  | .contentOwned, _, .named _ ts _ _ => ts.take 1
  | .fieldsOwned, some d, .named _ ts cs fs
  | .payloadFieldsOwned, some d, .named _ ts cs fs => d.fields.map fun f => f.ty.subst ts cs fs
  | _, _, _ => []

/-- The entry type is independent of whether a subscript names a
byte key of an owned map or an offset in a captured selection. -/
def slotType (inv : Inventory) (t : Ty) : Option Ty :=
  match (rowOf inv t).parts, t with
  | .entriesOwned, .named _ (v :: _) _ _
  | .entriesReached, .named _ (v :: _) _ _ => some (Ty.option v)
  | _, _ => elementType inv t

/-- A shared handle's state type: the type argument of a row whose release
ends a handle and whose parts reach a shared state, `Shared<T>` and
`SharedRead<T>` [TYPE-12]. A frozen object's value is no state an atomic
statement reaches, so `Frozen<T>` has none. -/
def stateType (inv : Inventory) (t : Ty) : Option Ty :=
  match (rowOf inv t).release, (rowOf inv t).parts, t with
  | .handle, .stateReached, .named _ (s :: _) _ _ => some s
  | _, _, _ => none

/-- What a handle of another object than a shared one names: a frozen
object's value, or the state of a decision cell's word [TYPE-12]. -/
def contentType (inv : Inventory) (t : Ty) : Option (ObjKind × Ty) :=
  match (rowOf inv t).release, (rowOf inv t).parts, (rowOf inv t).shared, t with
  | .handle, .valueReached, _, .named _ (s :: _) _ _ => some (.frozen, s)
  | .handle, _, .oneWordCell, _ => some (.word, Ty.prelude "DecisionState" [])
  | _, _, _, _ => none

/-- Whether a value with no parts is a value of a primitive type, as
`HasType` says of an integer, a float and `unit`. -/
def rowScalar (t : Ty) (v : Owned) : Bool :=
  match t, v with
  | .unit, .unit => true
  | _, _ => (NumTy.ofTy? t).any fun n => isValueOf n v

/-- The const argument that a type's `len` or `cap` equals in every state,
where its Measures cell gives a constant one: `Array<T, N>`, `Slots<T, N>` and
`Ring<T, N>` [TYPE-12]. -/
def constantSize (inv : Inventory) (t : Ty) : Option Nat :=
  if (rowOf inv t).measures.any fun c => c == .lenConstant || c == .capConstant then
    match t with
    | .named _ _ [.lit n] _ => some n
    | _ => none
  else none

/-- Whether a type is a read-only handle, a `SharedRead<T>` [SHARE-1]. -/
def readOnlyHandle : Ty → Bool
  | .named (.prelude "SharedRead") .. => true
  | _ => false

/-- A type's Drop cell with its declaration test: drop as TYPE-12 decides it,
or else `declaredNodrop` where the type's own declaration carries `nodrop`,
whatever its parts, and `unavailable` where only a part lacks drop. -/
def dropStatusOf (inv : Inventory) (t : Ty) : DropStatus :=
  if decideDrop inv [] t then .allowed
  else if inv.modifierOf t == .nodrop then .declaredNodrop
  else .unavailable

/-- A complete projection, including the cells unused by LawfulCells.
The release action belongs to this value alone. Its parts get their own
actions on the release walk. -/
def actualCells (inv : Inventory) (lengths : Owned → Option (List Nat)) : TypeCells Ty :=
  { copy := decideCopy inv []
    dropStatus := dropStatusOf inv
    fields := fieldTypes inv
    variants := payloadTypes inv
    elem := slotType inv
    canHoldElements := fun t => !hasZeroElementCapacity inv t
    keyed := fun t => (rowOf inv t).parts == .entriesOwned
    keySet := fun t => (rowOf inv t).measures.contains .bytesBounded
    entryView := fun t => if (rowOf inv t).parts == .entriesReached then slotType inv t else none
    window := fun t => rowWindow (rowOf inv t)
    handle := rowHandle inv
    state := stateType inv
    content := contentType inv
    scalar := rowScalar
    size := constantSize inv
    noValue := fun t => (rowOf inv t).parts == .payloadFieldsOwned && (payloadTypes inv t).isEmpty
    readOnly := readOnlyHandle
    run := fun t => match t with
      | .run .. => true
      | _ => false
    primitive := rowPrimitive inv
    scalar := scalarOf
    releaseAction := releaseAction inv []
    word := Ty.u64
    subscript := fun t => slotCell (rowOf inv t)
    rangeKind := rowRange inv
    pageSize := fun t => if (rowOf inv t).subscript.contains .page then pageFor inv t else 0
    segmented := fun t => (rowOf inv t).subscript.contains .segmentOffset
    segmentExtent := fun _ => checkedExtent lengths }

/-- OP-13 supplies these operations on the machine's Owned representation. -/
structure SegmentOps where
  make : List Nat → Owned → Owned
  lengths : Owned → Option (List Nat)

/-- The underlying run fills every slot. Its element count can differ
from the public length even when every segment is empty. -/
def segmentRun : WindowLayout :=
  { WindowLayout.machine false with len := [Layout.cap] }

def ReadsBack (op : SegmentOps) : Prop :=
  ∀ (ns : List Nat) (fill : Owned), ns.sum ≤ u64Max → ns.length ≤ u64Max →
    let v := op.make ns fill
    op.lengths v = some ns ∧ op.lengths (segmentMetadata v) = some ns ∧
    storedTotal v = some ns.sum ∧
    segmentRun.view v = some ⟨(segmentsOf ns fill).flatten, ns.sum, 0⟩ ∧
    (∀ i n, ns[i]? = some n →
      checkedExtent op.lengths v i = some ((ns.take i).sum, (ns.take i).sum + n)) ∧
    (∀ i, ns.length ≤ i → checkedExtent op.lengths v i = none) ∧
    ∀ inv elem,
      let tc := actualCells inv op.lengths
      let t := Ty.prelude "Segments" [elem]
      tc.segmented t = true ∧ windowShaped tc t v = true ∧
      ∀ (st : Store) q, st.get? q = some (.owned v) →
        descriptor st q = some (ns.length, 0, ns.sum) ∧
        ∀ val : Valuation,
          selStep tc val st (.one q) (.segAll t) =
            some (.elems q.run (slotPlaces (tc.subscript t) q 0 ns.sum (offsets 0 ns.sum))) ∧
          (∀ i n, ns[val i]? = some n →
            let a := (ns.take (val i)).sum
            selStep tc val st (.one q) (.segment t i) =
              some (.elems q.run (slotPlaces (tc.subscript t) q 0 ns.sum (offsets a (a + n))))) ∧
          ∀ act b, concretize tc val st act b = some (.one q) →
            lenOf tc val st act b = some ns.length ∧
            lenOf tc val st act (b.extend [.segAll t]) = some ns.sum ∧
            ∀ i n, ns[val i]? = some n →
              lenOf tc val st act (b.extend [.segment t i]) = some n

end L3

/-- Construction must produce a value with the prescribed lengths even
for the empty list and for repeated boundaries. -/
def SegmentReadback : Prop := ∃ op, L3.ReadsBack op

/-- Arbitrary other cells and an arbitrary reader of the metadata left
by segmentMetadata. A page length may be zero without an element layout. -/
def RowCellsLawful : Prop :=
  ∀ inv page lengths rest, LawfulCells (L3.rowCells inv page lengths rest)

/-- The same implementation must both read back its constructions and
supply the cells of RealizesProgram. -/
def ActualCellsLawful : Prop :=
  ∃ op, L3.ReadsBack op ∧ ∀ inv, L3.Regular inv →
    let tc := L3.actualCells inv op.lengths
    tc = L3.rowCells inv (L3.pageFor inv) op.lengths tc ∧ LawfulCells tc ∧
    (∀ t, L3.Concrete inv t → ownedPartTypes tc t = ownedStepTys inv t) ∧
    ∀ t e pair, (rowOf inv t).subscript.contains .page = true →
      elementType inv t = some e → layoutOf inv e = some pair →
      tc.pageSize t = pageLength (strideCeiling pair) ∧ 0 < tc.pageSize t

end Kernel
