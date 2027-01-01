module

public import Whitefoot.LayoutWords
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.StateRows
public import Whitefoot.StateSourceCode
public import Whitefoot.TypeProof.Segments
public import Whitefoot.Typing
public import Whitefoot.ValidityDigest
public import Whitefoot.WindowRecords

/-!
# The setting the chapters' own definitions give (parts L3 to L9)

The statements of parts L7 and L8 hold of every setting that meets
`StateLaws`. `chapterSetting` is the one a program has: each field is a
definition of the part that owns it, over the program's inventory, or a named
input of `ChapterInput` that another part fills. It mentions no program.

* **Types.** `Ty` is part L3's modes and types, `MT`, compared exactly.
  `MT.agrees` is no equality: a type that does not read agrees with every type.
* **Parts and slots.** A field's, a payload's and an element's type, and the
  slot of an offset, come from the `TypeCells` chapter 7 reads
  (`ChapterInput.cells`), so an offset has one slot in both chapters. A map is
  indexed by keys, so its entries are no elements of it. A view of selected
  entries has them as elements, in the order of the selection. A type that
  holds the run a reference names is no type of a program, and has no such
  part.
* **Words.** `MeasureCell.read` reads a measure from its word, bounded as the
  type's Measures cell bounds it: a constant measure is the type's constant
  whatever the word holds, and a length is at most a constant capacity. So what
  the cell states of a measure (`MeasureCell.facts`) holds of every value, one
  that is none of its type too, and a length bears on a subscript only by
  whether it admits the offset. In a value of the type the measure is the word itself, since
  `typed` admits no other word (`MeasureCell.admits`). The facts name the
  measure alone, and not all the cell states: the law `measures` speaks of any
  value in any frame that holds it, where another measure of the value may have
  no reading. `LEAN-L8/1880.md` lists the facts left out.
* **Layout.** The words a lookup reads are fixed by the type (`layoutWords`),
  and each lookup reads no others.
* **History.** The digest of the trace (`ValidityDigest`), which answers as
  the trace does.
-/

@[expose] public section


namespace Kernel

/-! ## The cells over modes -/

/-- The cells of a value's type, over modes and types. A reference is copied
and has no part. -/
def TypeCells.overModes (tc : TypeCells Ty) : TypeCells MT where
  copy
    | .owned t => tc.copy t
    | .ref _ => true
    | .unread _ => false
  dropStatus
    | .owned t => tc.dropStatus t
    | .ref _ => .allowed
    | .unread _ => .unavailable
  fields
    | .owned t => (tc.fields t).map .owned
    | _ => []
  variants
    | .owned t => (tc.variants t).map (·.map .owned)
    | _ => []
  elem
    | .owned t => (tc.elem t).map .owned
    | _ => none
  window
    | .owned t => tc.window t
    | _ => false
  subscript
    | .owned t => tc.subscript t
    | _ => { injective := false, reads := false, slot := fun _ _ i => i }
  rangeKind
    | .owned t => tc.rangeKind t
    | _ => none
  pageSize
    | .owned t => tc.pageSize t
    | _ => 0
  segmentExtent
    | .owned t => tc.segmentExtent t
    | _ => fun _ _ => none
  segmented
    | .owned t => tc.segmented t
    | _ => false
  handle
    | .owned t => tc.handle t
    | _ => false
  primitive
    | .owned t => tc.primitive t
    | _ => false
  scalar
    | .owned t, v => tc.scalar t v
    | _, _ => false
  cell
    | .owned t => tc.cell t
    | _ => false
  releaseAction
    | .owned t => tc.releaseAction t
    | _ => false
  word := .owned tc.word
  size
    | .owned t => tc.size t
    | _ => none
  noValue
    | .owned t => tc.noValue t
    | _ => false
  object
    | .owned t => (tc.object t).map fun p => (p.1, .owned p.2)
    | _ => none
  canHoldElements
    | .owned t => tc.canHoldElements t
    | _ => false
  keyed
    | .owned t => tc.keyed t
    | _ => false
  keySet
    | .owned t => tc.keySet t
    | _ => false
  entryView
    | .owned t => (tc.entryView t).map .owned
    | _ => none
  entryOrder := tc.entryOrder
  readOnly
    | .owned t => tc.readOnly t
    | _ => false
  run
    | .owned t => tc.run t
    | _ => false

/-! ## Words and measures -/

/-- The part of a value that holds a measure's word. A page count is computed
from the length, and a run's length is the number of its elements. -/
def MeasureCell.part : MeasureCell → Option Nat
  | .lenConstant | .lenExact | .lenBounded | .pageCount => some Layout.len
  | .capConstant | .capExact | .bytesBounded => some Layout.cap
  | .headBounded => some Layout.head
  | .runLen | .noMeasure => none

/-- A stored number as a measure's cell bounds it, beside the type's other
measures `cells` and its constant capacity `cap`, where it has one [TYPE-12]:
a constant measure is the capacity, and an exact length or a head is at most
a constant one. -/
def MeasureCell.bounded (cells : List MeasureCell) (cap : Option Nat) (n : Nat) : MeasureCell → Nat
  | .lenConstant | .capConstant => cap.getD n
  | .lenExact | .headBounded => if cells.contains .capConstant then (cap.map (min n)).getD n else n
  | _ => n

/-- Consequences of the reading alone, including constant capacities.
The bounds involving a second reading are given by `ChapterInput.measureLink`. -/
def MeasureCell.facts (cells : List MeasureCell) (cap : Option Nat) (y : Term) : MeasureCell → List Rel
  | .lenConstant | .capConstant => (cap.map fun (c : Nat) => Rel.cmp .eq y (.lit 64 false c)).toList
  | .lenExact | .headBounded =>
    if cells.contains .capConstant then (cap.map fun (c : Nat) => Rel.cmp .le y (.lit 64 false c)).toList else []
  | _ => []

/-- A measure's value in a value: the type's constant where the measure is
one, its word as the cell bounds it, the page count of a length at pages of
`page` elements, or a run's number of elements. -/
def MeasureCell.read (cells : List MeasureCell) (cap : Option Nat) (page : Nat) (w : Owned) (c : MeasureCell) :
    Option Nat :=
  let word := c.part.bind fun i => (w.numberAt i).map fun n => c.bounded cells cap n
  match c with
  | .runLen => some w.partCount
  | .pageCount => (w.numberAt Layout.len).map (Kernel.pageCount page)
  | .lenConstant | .capConstant => cap.or word
  | _ => word

/-- Whether a value's word for a measure is a `u64` within the cell's
bounds. -/
def MeasureCell.admits (cells : List MeasureCell) (cap : Option Nat) (w : Owned) (c : MeasureCell) : Bool :=
  c.part.all fun i => (w.wordAt i).any fun n => c.bounded cells cap n == n

/-! ## What other parts fill -/

/-- What a program and the parts still to come give the setting. -/
structure ChapterInput where
  /-- The declarations a type may name (L3). -/
  inv : Inventory
  /-- One interpretation of the layouts of symbolic element types [OP-13].
  A known layout always takes precedence. -/
  symbolicLayout : Ty → Nat × Nat
  /-- The order in which a release takes a map's entries (L4). -/
  order : EntryOrder
  /-- The type of each named const and const generic, and the integer it folds
  to where it is one (`evalConsts`, L3). One table serves the whole program, so
  each constant has a name of its own in it, which the source trees use: not
  that of another function's const generic or another module's constant, nor
  that of a binding it does not compete with [TYPE-6]. -/
  consts : String → Option (MT × Option Int)
  /-- What a function's effect row names below a parameter (L6). -/
  rowPaths : String → String → List RowRegion
  /-- The entries a function's effect row writes (L6). -/
  rowWrites : String → List (String × RowRegion)
  /-- The operation table row a function is the record of (L5). -/
  rowOp : String → Option String
  /-- A construction's value at its instance, including its type arguments. -/
  constructed : String → List (MT × Owned) → Option Owned
  /-- The reference parameters of a row's record in order, each with its place
  among the operands (L6). -/
  rowRefs : String → List (String × Nat)
  /-- The functions of a function's component of the call graph (L6). -/
  component : String → List String
  /-- The invariants the program's types carry, each a clause (L11). -/
  Carried : Type
  carries : MT → List Carried
  carriedClause : Carried → String × Stated
  /-- The fields accessible where the relations are written [MOD-5] (L13). -/
  accessible : MT → String → Bool
  /-- The most parts below one another in a value of the program's types (L3). -/
  partDepth : Nat

/-- Whether a Parts cell gives a type elements. -/
def PartsCell.hasElements : PartsCell → Bool
  | .elementsOwned | .elementsReached | .entriesReached => true
  | _ => false

namespace ChapterInput

variable (I : ChapterInput)

/-- The cells chapter 7 reads. -/
def cells : TypeCells Ty := { L3.actualCells I.inv L3.segmentOps.lengths with entryOrder := I.order }

/-! ## Parts -/

/-- A part's type, which is no reference's run. -/
def _root_.Kernel.partMode : Ty → Option MT
  | .run .. => none
  | t => some (.owned t)

/-- A field of a type that holds its fields, a `Box`'s content among them: its
place among the declared ones, and its type. An enum's row holds payload
fields. -/
def field : MT → String → Option (Nat × MT)
  | .owned t, f =>
    if (rowOf I.inv t).parts == .payloadFieldsOwned then none else
      (I.inv.declOf t).bind fun d => (indexIn f (d.fields.map (·.name))).bind fun i =>
        ((I.cells.fields t)[i]?).bind fun u => (partMode u).map fun m => (i, m)
  | _, _ => none

/-- The variants of an enum, by its row, in the order of their tags. -/
def tagged : MT → Option (List Variant)
  | .owned (.named id ts cs fs) =>
    if (rowOf I.inv (.named id ts cs fs)).parts == .payloadFieldsOwned then (I.inv.find? id).map (·.variantsByTag id)
    else none
  | _ => none

def variants (t : MT) : Option (List String) := (I.tagged t).map (·.map (·.name))

/-- A field of a variant: its place among the variant's, and its type. -/
def payloadField : MT → String → String → Option (Nat × MT)
  | .owned t, vn, f =>
    (I.tagged (.owned t)).bind fun vs => (indexIn vn (vs.map (·.name))).bind fun k =>
      (vs[k]?).bind fun v => (indexIn f (v.fields.map (·.name))).bind fun i =>
        ((I.cells.variants t)[k]?).bind fun us => (us[i]?).bind fun u => (partMode u).map fun m => (i, m)
  | _, _, _ => none

/-- The names a type's fields and its variants' are declared under. -/
def partNames : MT → List SStep
  | .owned t =>
    match I.inv.declOf t with
    | some d => d.fields.map (fun f => SStep.field f.name) ++
        d.variants.flatMap fun v => v.fields.map fun f => SStep.payload v.name f.name
    | none => []
  | _ => []

/-- The steps to the parts one step below a value, each with its type, in the
order declared [STATE-4]. A `Box` declares its content. -/
def partSteps (ty : MT) : List (SStep × MT) :=
  (I.partNames ty).filterMap fun s =>
    match s with
    | .field f => (I.field ty f).map fun e => (s, e.2)
    | .payload vn f => (I.payloadField ty vn f).map fun e => (s, e.2)
    | .index _ => none

/-- The element type of storage, a run or a selection in capture order. A map itself has byte keys. -/
def element : MT → Option MT
  | .owned t => if I.cells.keyed t then none else (I.cells.elem t).bind partMode
  | _ => none

/-- The type of a map's entry, which lies in the slot its key numbers. -/
def entry : MT → Option MT
  | .owned t => if I.cells.keyed t then (I.cells.elem t).bind partMode else none
  | _ => none

/-! ## Measures and slots -/

/-- The cell of a type's measure of a name. -/
def measureCell : MT → String → Option MeasureCell
  | .owned t, m => (measuresOf I.inv t).find? (·.name == m)
  | _, _ => none

/-- Symbolic measures use the same layout for each occurrence of an element
type. Physical page selection continues to use the machine's cells. -/
def measurePage (t : Ty) : Nat :=
  let e := (elementType I.inv t).getD t
  pageLength (strideCeiling ((layoutOf I.inv e).getD (I.symbolicLayout e)))

def measureNat : MT → String → Owned → Option Nat
  | .owned t, m, w =>
    (I.measureCell (.owned t) m).bind fun c =>
      c.read (measuresOf I.inv t) (constCapacityOf t) (I.measurePage t) w
  | _, _, _ => none

/-- An element storage row declares measures only with its element type.
The same condition governs facts from a read and links to sibling reads. -/
def measureReady (t : Ty) : Bool :=
  !(rowOf I.inv t).parts.hasElements || (I.cells.elem t).isSome

def measureFacts : MT → String → Term → List Rel
  | .owned t, m, y =>
    if I.measureReady t then
      ((I.measureCell (.owned t) m).map fun c => c.facts (measuresOf I.inv t) (constCapacityOf t) y).getD []
    else []
  | _, _, _ => []

def measureLink : MT → String → MeasureLink
  | .owned t, m =>
    if I.measureReady t then
      match I.measureCell (.owned t) m with
      | some .lenExact | some .headBounded =>
        if (measuresOf I.inv t).contains .capExact then .capacity else .none
      | some .pageCount => .pages
      | _ => .none
    else .none
  | _, _ => .none

/-- Where a value keeps a measure. -/
def measurePath (ty : MT) (m : String) : Option Path := (I.measureCell ty m).bind fun c => c.part.map ([·])

/-- Whether a type is the run a reference names, whose value is its elements
alone, in order. -/
def _root_.Kernel.MT.isRun : MT → Bool
  | .owned (.run ..) => true
  | _ => false

/-- A circular window's capacity and head, which tell its slots [WIN-1]. -/
def headWords : MT → List Path
  | .owned t => if (I.cells.subscript t).reads then [[Layout.cap], [Layout.head]] else []
  | _ => []

/-- The words a lookup reads beside the measured one [WIN-1]: a circular
window's capacity and head, for a subscript and for the length that bounds
it; for a segment the boundaries, beside the capacity and the head; and for
any other selector of a row every word, with the boundaries. A run has no
words. -/
def layoutWords (ty : MT) (q : LayoutQuery) : List Path :=
  if ty.isRun || (I.element ty).isNone then [] else
    match q with
    | .slot _ => I.headWords ty
    | .measure m => if m == "len" then I.headWords ty else []
    | .segment _ => [[Layout.cap], [Layout.head], [Layout.bounds]]
    | .rowSlots _ => [[Layout.len], [Layout.cap], [Layout.head], [Layout.bounds]]

/-- Every word a lookup reads. -/
def lookupPaths (ty : MT) (q : LayoutQuery) : List Path :=
  let m := match q with
    | .measure name => name
    | _ => "len"
  (I.measurePath ty m).toList ++ I.layoutWords ty q

/-- The slot of a subscript [WIN-1]: of an offset below the length, the slot
the type's cell gives, and in a circular window none at or past its capacity,
where the slots would repeat. An offset into a run of segments selects a segment, which is no
slot. -/
def slot : MT → Owned → Int → Option Nat
  | .owned t, w, z =>
    if (I.element (.owned t)).isNone || I.cells.segmented t then none else
      (I.measureNat (.owned t) "len" w).bind fun n =>
        if 0 ≤ z ∧ z.toNat < n then
          if (I.cells.subscript t).reads then
            (w.wordAt Layout.cap).bind fun c => (w.wordAt Layout.head).bind fun h =>
              if z.toNat < c then some ((I.cells.subscript t).slot h c z.toNat) else none
          else some z.toNat
        else none
  | _, _, _ => none

/-- An offset a position gives. -/
def offsetAt (idx : String → Option Int) (x : String) : Option Nat :=
  (idx x).bind fun z => if 0 ≤ z then some z.toNat else none

/-- The offsets a row's selector names in a storage of capacity `c` [REF-4,
WIN-2]. An interval's are the positions themselves. Words that say a window
holds more than its capacity give it no parts, for in a ring the slot of its
last offset would be an earlier element's [WIN-1]. A segment lies where the
boundaries say, and the count of segments says only whether there is one at the
position [OP-13]. -/
def rowOffsets (t : Ty) (w : Owned) (c : Nat) (idx : String → Option Int) : SRowSelection → Option (List Nat)
  | .page i =>
    if I.cells.pageSize t = 0 then none else
      (w.wordAt Layout.len).bind fun n =>
        (offsetAt idx i).map fun k => offsets (k * I.cells.pageSize t) (min ((k + 1) * I.cells.pageSize t) n)
  | .segment i =>
    if I.cells.segmented t then
      (offsetAt idx i).map fun (k : Nat) =>
        if lengthAdmits (w.at? [Layout.len]) k then
          ((I.cells.segmentExtent t w k).map fun (a, b) => offsets a b).getD []
        else []
    else none
  | .window p =>
    (w.wordAt Layout.len).bind fun n =>
      if I.cells.window t && decide (n ≤ c) then (windowPart? p).map fun part => partOffsets part n c else none
  | .all => (w.wordAt Layout.len).map fun n => offsets 0 (filledEnd I.cells t n c)
  | _ => none

/-- The slots a row's selector names. Every element of a run is a slot of its
own. -/
def rowSlots : MT → Owned → SRowSelection → (String → Option Int) → Option (List Nat)
  | .owned t, w, sel, idx =>
    if (I.element (.owned t)).isNone then none
    else if (MT.owned t).isRun then
      match sel with
      | .all => some (List.range w.partCount)
      | _ => none
    else
      (w.wordAt Layout.head).bind fun h => (w.wordAt Layout.cap).bind fun c =>
        (I.rowOffsets t w c idx sel).map (·.map ((I.cells.subscript t).slot h c))
  | _, _, _, _ => none

/-- The type of a range's private projection: the run of the elements. -/
def projectionTy (ty : MT) : MT :=
  match I.element ty with
  | some (.owned e) => .owned (.run false e)
  | _ => ty

/-! ## Values -/

/-- Whether a run of segments has the boundaries of its segments [OP-13]: one
more than its `len`, each a `u64`, the first zero, none below the one before
it, and the last the number of its elements. -/
def _root_.Kernel.Owned.boundaried (w : Owned) : Bool :=
  (L3.segmentsLengths w).any fun ns =>
    w.wordAt Layout.len == some ns.length && w.wordAt Layout.cap == some ns.sum &&
      w.at? [Layout.bounds] ==
        some (.agg false 0 (Parts.ofList ((L3.boundariesOf ns).map fun (b : Nat) => some (Owned.int 64 false b))))

/-- Whether the words of a storage value are ones its type admits: the three
are numbers, the head at most the capacity in a circular window [WIN-1] and
zero in any other storage, each measure's is within the bounds of its cell, and
a run of segments has their boundaries. -/
def describes (t : Ty) (w : Owned) : Bool :=
  (w.wordAt Layout.len).isSome &&
    ((w.wordAt Layout.head).any fun h => (w.wordAt Layout.cap).any fun c =>
      if (I.cells.subscript t).reads then decide (h ≤ c) else h == 0) &&
    (measuresOf I.inv t).all (MeasureCell.admits (measuresOf I.inv t) (constCapacityOf t) w) &&
    (!I.cells.segmented t || w.boundaried)

/-- What the fit of a value of a type (`fitsTy`) says of it at every level, in
the terms a law reads: a value that fits is `proper` (`proper_of_fits`), and
nothing is asked of a value here. An integer has its type's width and sign and
lies in its range, and a float is an encoding of its format. A storage's words
are the ones its type admits; only a Box, map or key set is an allocation.
A struct has tag 0 and an enum holds one of its variants. The fuel is the value's size, which every step down consumes. -/
def proper : Nat → Ty → Owned → Bool
  | 0, _, _ => false
  | n + 1, t, v =>
    match v with
    | .int b s z => t == .int b s && inRange b s z
    | .float w x => t == .float w && (FloatFmt.ofWidth? w).any fun f => isFloatValue f x
    | .unit => t == .unit
    | .handle _ => I.cells.handle t
    | .keyed _ => false
    | .agg heap tag parts =>
      match I.cells.elem t with
      | some e =>
        tag == 0 && heap == I.cells.keyed t &&
          (match parts with
           | .full _ (.full _ (.full _ (.full (.keyed s) _))) =>
             I.cells.keyed t && s.fits (fun w _ => proper n e w) [] 0
           | .full _ (.full _ (.full _ (.full (.agg h k slots) _))) =>
             !h && k == 0 && I.describes t v && slotsFitF (fun w _ => proper n e w) [] 0 slots
           | _ => false)
      | none =>
        if (I.cells.variants t).isEmpty then
          !I.cells.noValue t && tag == 0 && heap == (isCell I.inv t || I.cells.keySet t) &&
            if I.cells.keySet t then
              (measuresOf I.inv t).all (MeasureCell.admits (measuresOf I.inv t) none v)
            else partsFitF (fun u w _ => proper n u w) [] 0 (I.cells.fields t) parts
        else
          !heap && ((I.cells.variants t)[tag]?).any fun fs => partsFitF (fun u w _ => proper n u w) [] 0 fs parts

/-- Whether a value is a value of a type [TYPE-12]: chapter 7's one judgment of
it, `fitsTy`. No value is a run. -/
def typed (w : Owned) : MT → Bool
  | .owned t => fitsTy I.cells t w
  | _ => false

/-- The four rows at the ends of a window each select their first operand as the
one window. -/
def endAdmits : Bool → MT → Option MT → Bool
  | front, .owned t, none =>
    ((cond front winTakeFront winTakeBack).admits [t]).isSome && (I.element (.owned t)).isSome
  | front, .owned t, some (.owned e) =>
    ((cond front winPlaceFront winPlaceBack).admits [t, e]).isSome && (I.element (.owned t)).isSome
  | _, _, _ => false

/-- Each retained window has an element type for the slot operations of
the state. Even an empty window needs one when growth makes new slots. -/
def selectableWindows (row : WindowRow) (ts : List Ty) : Bool :=
  (WindowRecords.windowRefs row.op).all fun ref =>
    (ts[ref.2]?).any fun t =>
      (if row.boxed then boxContent t else some t).any fun u => (I.element (.owned u)).isSome

/-- The same window evaluator as the supplied record, on the operand types
and values that the row admits. The state keeps the windows and the result. -/
def storedWindow (row : WindowRow) (ts : List Ty) (vs : List Owned) : Option (List Owned × Owned) := do
  guard ((row.admits ts).isSome && I.selectableWindows row ts)
  let r ← row.eval Layouts.machine ts vs
  return (r.windows, r.result)

/-- The operation's answer at the state's operands. Construction instances
supply their own type arguments and never leave a window behind. -/
def rowStored (op : String) (os : List (MT × Owned)) : Option (List Owned × Owned) := do
  guard (os.all fun x => I.typed x.2 x.1)
  match windowRows.find? (·.op.spelling == op) with
  | some row => I.storedWindow row (← os.mapM fun x => MT.ownedTy? x.1) (os.map (·.2))
  | none => return ([], ← I.constructed op os)

/-- An integer type's least and greatest value. -/
def _root_.Kernel.MT.range : MT → Option (Int × Int)
  | .owned (.int bits signed) =>
    if signed then some (-((2 : Int) ^ (bits - 1)), (2 : Int) ^ (bits - 1) - 1)
    else some (0, (2 : Int) ^ bits - 1)
  | _ => none

/-- Two modes and types are one. -/
def _root_.Kernel.MT.same : MT → MT → Bool
  | .owned a, .owned b => a.beq b
  | .ref (.one a), .ref (.one b) => a.beq b
  | .ref (.run p a), .ref (.run q b) => p == q && a.beq b
  | .unread a, .unread b => a == b
  | _, _ => false

/-! ## The setting -/

/-- What the relation language reads. -/
def relSetting : RelSetting where
  Ty := MT
  sameTy := MT.same
  named s := (numTyNamed? s).map .owned
  int b s := .owned (.int b s)
  float w := some (.owned (.float w))
  isInteger
    | .owned (.int ..) => true
    | _ => false
  unsigned
    | .owned (.int _ false) => true
    | _ => false
  isEquality
    | .owned t => decideEq I.inv [] t
    | _ => false
  variants := I.variants
  field := I.field
  payloadField := I.payloadField
  accessible := I.accessible
  referent
    | .ref (.one t) => some (.owned t)
    | .ref (.run p e) => some (.owned (.run p e))
    | _ => none
  element := I.element
  slotsPath ty := if ty.isRun then [] else [Layout.slots]
  slot := I.slot
  hasMeasure
    | .owned t, m => (I.measureCell (.owned t) m).isSome && I.measureReady t
    | _, _ => false
  measure ty m w := (I.measureNat ty m w).map Int.ofNat
  History := ValidityDigest
  refValid := ValidityDigest.valid
  rowType r targs tys :=
    match targs.mapM MT.ownedTy?, tys.mapM MT.ownedTy? with
    | some ts, some us => (opRowType I.inv [] r ts us).map .owned
    | _, _ => none
  rowTotal r targs :=
    match targs.mapM MT.ownedTy? with
    | some ts => opRowTotal [] r ts
    | none => false
  rowQuery := opRowQuery
  rowValue r targs tys vs :=
    match targs.mapM MT.ownedTy?, tys.mapM MT.ownedTy? with
    | some ts, some us => opRowValue r ts us vs
    | _, _ => none
  constant := I.consts
  Carried := I.Carried
  carries := I.carries

/-- Both run kinds store their elements in capture order. -/
theorem listedRunLayout (paged : Bool) (e : Ty) :
    I.relSetting.ListedLayout (.owned (.run paged e)) := by
  intro element V z lo hi
  change (I.element (.owned (.run paged e))).isSome = true at element
  obtain ⟨el, elem⟩ := Option.isSome_iff_exists.mp element
  have len : I.measureNat (.owned (.run paged e)) "len" V = some V.partCount := by cases paged <;> rfl
  have whole : I.cells.segmented (.run paged e) = false := by cases paged <;> rfl
  have reads : (I.cells.subscript (.run paged e)).reads = false := by cases paged <;> rfl
  have found : I.slot (.owned (.run paged e)) V z = some z.toNat := by
    simp only [slot, elem, whole, len, reads]
    simp [lo]
    omega
  show (I.slot (.owned (.run paged e)) V z).map _ = _
  rw [found]
  rfl

/-- The setting of a program. -/
def chapterSetting : StateSetting where
  toRelSetting := I.relSetting
  listedLayout
    | .owned (.run paged e) => some ⟨I.listedRunLayout paged e⟩
    | _ => none
  rangeBinding := ValidityDigest.range
  truth := .owned Ty.bool
  rangeCells := some I.cells.overModes
  projectionTy := I.projectionTy
  typed := I.typed
  range := MT.range
  rowCmp := cmpOfRow
  rowTruth := truthOfRow
  rowFacts := exactRowFacts
  commutes := exactRowCommutes
  apply r ws := (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption
  measureFacts ty m _ y := I.measureFacts ty m y
  measureLink := I.measureLink
  constBounds x := (I.consts x).bind fun (_, z) => z.map fun z => (z, z)
  rowPaths := I.rowPaths
  rowSlots := I.rowSlots
  measurePath ty _ m := I.measurePath ty m
  entry := I.entry
  word ty p :=
    match ty with
    | .owned t => !(MT.owned t).isRun && wordPath I.cells t p
    | _ => false
  layoutSupport ty _ q := I.layoutWords ty q
  lookupReads ty k m :=
    (I.measurePath ty m).all fun p => (I.lookupPaths ty (.lookup 0 k)).any fun d => !pathsApart p d
  rowWrites := I.rowWrites
  rowOp := I.rowOp
  endAdmits := I.endAdmits
  rowStored := I.rowStored
  rowRefs := I.rowRefs
  component := I.component
  carriedClause := I.carriedClause
  theoryContra := ObligationProblem.contra I.relSetting
  theorySup := ObligationProblem.sup I.relSetting
  partSteps := I.partSteps
  partDepth := I.partDepth
  partCeiling := 512
  rowKey r := some (rowKeyParts r)
  floatOf
    | .owned (.float n) => some n
    | _ => none

end ChapterInput

end Kernel
