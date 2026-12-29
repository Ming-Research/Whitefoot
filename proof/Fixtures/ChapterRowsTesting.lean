import Fixtures.ChapterSetting
import Fixtures.WindowLaws

/-!
# The row laws at the types a program has (OP-17, PRE-1, #2074, #2128)

`ChapterInput.Lawful.rowKeeps` and `rowChanges` are premises of the chapters'
setting, which the parts that fill the operation table's rows owe.
`WindowLaws.lean` evaluates the laws on a fixture's windows. Here they are
evaluated on `chapterSetting`, whose slots
and words come from TYPE-12's table, filled with the table's own rows and the
effect rows PRE-1 declares, at a value of each window type a record admits.
A setting in which a law failed would leave the theorems nothing to say of a
program.
-/

namespace ChapterRowsTesting

open Kernel ChapterSettingCases
open StateCounter.CallValues (records paramsOf)
open StateCounter.CallPremisesTesting (recordRow)

/-- `own`'s program with the table's rows. `typedOnly` says that a row answers
only at operands of its types. -/
def filled (typedOnly : Bool) (writes : String → List (String × RowRegion) := recordRow) : ChapterInput :=
  { input with
    rowOp := fun f => (records.lookup f).map fun _ => f
    rowWrites := writes
    rowRefs := fun f => (paramsOf f).zipIdx.filterMap fun ((x, isRef), i) => if isRef then some (x, i) else none
    rowStored := fun op os => do
      guard (!typedOnly || os.all fun o => σ.typed o.2 o.1)
      let (row, _) ← records.lookup op
      let r ← row.eval Layouts.machine (← os.mapM fun o => MT.ownedTy? o.1) (os.map (·.2))
      some (r.windows, r.result) }
def table : StateSetting := (filled true).chapterSetting

/-- A window of the elements `es` with `cap` slots, from the slot `head` on. -/
def win (t : Ty) (es : List Int) (cap : Nat) (head : Nat := 0) : MT × Owned :=
  (.owned t, storage es.length cap head (View.slots { elems := es.map byte, cap, head }))
def number (z : Int) : MT × Owned := (.owned Ty.u64, .int 64 false z)
def value (z : Int) : MT × Owned := (.owned Ty.u8, byte z)

/-- The calls of the records that write parts of a window of the type `t`, whose
elements start at `head`. -/
def calls (t : Ty) (head : Nat) (indexed : Bool := true) : List (String × List (MT × Owned)) :=
  let w := fun es => win t es 4 head
  [("place_back", [w [7, 8], value 9]), ("place_back", [w [], value 9]), ("place_back", [w [5, 6, 7], value 9]),
   ("take_back", [w [7, 8, 9]]), ("take_back", [w [7]]), ("take_back", [w [5, 6, 7, 8]]), ("clear", [w [7, 8]])] ++
  if indexed then
    [("insert_at", [w [7, 8], number 1, value 9]), ("remove_at", [w [7, 8, 9], number 0]), ("append", [w [7, 8], w [5]]),
     ("append", [w [], w [5, 6, 7, 8]]), ("split_off", [w [7, 8, 9], number 1, w [5]])]
  else []

/-- An element of 1024 bytes. -/
def big (z : Int) : Owned := storage 128 128 0 (List.replicate 128 (some (.int 64 false z)))
def bigT : Ty := Ty.prelude "Array" [Ty.u64] [.lit 128]
def paged (es : List Int) : MT × Owned := (.owned pagedT, storage es.length 8 0 (View.slots { elems := es.map big, cap := 8, head := 0 }))

def holds (σ : StateSetting) (op : String) (os : List (σ.Ty × Owned)) : Bool := WindowLaws.keeps σ op os

def shapes : List (Ty × Nat) :=
  [(Ty.prelude "Slots" [Ty.u8], 0), (Ty.prelude "Slots" [Ty.u8] [.lit 4], 0), (Ty.prelude "Ring" [Ty.u8], 3),
   (Ty.prelude "Ring" [Ty.u8] [.lit 4], 2)]
#guard shapes.all fun (t, h) => (calls t h).all fun (_, os) => os.all fun o => σ.typed o.2 o.1
#guard shapes.all fun (t, h) => (calls t h).all fun (op, os) => holds table op os
#guard [("place_back", [paged [1, 2, 3], (.owned bigT, big 9)]), ("take_back", [paged [1, 2, 3, 4, 5]]), ("clear", [paged [1]])].all
  fun (op, os) => os.all (fun o => σ.typed o.2 o.1) && holds table op os
-- A plain window appended to a ring, and the converse.
#guard [("append", [win ringT [7, 8] 4 3, win slotsT [5] 2]), ("append", [win slotsT [7, 8] 4, win ringT [5, 6] 3 2])].all
  fun (op, os) => holds table op os

-- Each of these rows, a growth and a ring's front rows change what their records list and nothing else.
def listed (op : String) (os : List (MT × Owned)) : Bool :=
  os.all (fun o => σ.typed o.2 o.1) && WindowLaws.changesListed table op os
#guard shapes.all fun (t, h) => (calls t h).all fun (op, os) => listed op os
#guard [("place_back", [paged [1, 2, 3], (.owned bigT, big 9)]), ("take_back", [paged [1, 2, 3, 4, 5]]), ("clear", [paged [1]])].all
  fun (op, os) => listed op os
#guard [("append", [win ringT [7, 8] 4 3, win slotsT [5] 2]), ("append", [win slotsT [7, 8] 4, win ringT [5, 6] 3 2]),
  ("place_front", [win ringT [7, 8] 4 3, value 9]), ("take_front", [win ringT [7, 8] 4 3])].all
  fun (op, os) => listed op os
def boxed (w : MT × Owned) : MT × Owned :=
  match w.1 with
  | .owned t => (.owned (StateCounter.HeaderChanges.boxed t), rebox w.2)
  | _ => w
#guard listed "grow" [boxed (win slotsT [7, 8] 3), number 5]
#guard listed "grow_paged" [boxed (paged [1, 2, 3]), number 12]

-- An empty window has no filled element to expose an unusable element type.
-- The capacity changes in both cases, but the overlay needs an element type
-- to make room for the new slot.
def emptyGrowth (t : Ty) : Bool :=
  let b := StateCounter.HeaderChanges.boxed t
  let os := [boxed (win t [] 0), number 1]
  os.all (fun o => σ.typed o.2 o.1) &&
    (winGrow.admits [b, Ty.u64]).isSome &&
    table.rowStored "grow" os == some ([rebox (storage 0 1 0 [none])], .unit)

def runSlots : Ty := Ty.prelude "Slots" [.run false Ty.u8]
#guard emptyGrowth slotsT && listed "grow" [boxed (win slotsT [] 0), number 1]
#guard emptyGrowth runSlots && (table.element (.owned runSlots)).isNone &&
  !WindowLaws.changesListed table "grow" [boxed (win runSlots [] 0), number 1]

-- What it says of the elements and the words of a real window.
def spared (op x : String) (w : MT × Owned) : List Int × List String := WindowLaws.spared table op x w.1 w.2
#guard spared "place_back" "w" (win ringT [7, 8] 4 3) == ([0, 1], ["cap", "head"])
#guard spared "take_back" "w" (win ringT [7, 8, 9] 4 3) == ([0, 1], ["cap", "head"])
#guard spared "split_off" "dst" (win slotsT [5, 6] 4) == ([0, 1], ["cap"])

-- An effect row that leaves out what the row writes breaks it: the length, and the slot appended to.
def unwritten (r : RowRegion) : StateSetting :=
  (filled true fun f => (recordRow f).filter fun e => e.2 != r).chapterSetting
#guard !holds (unwritten { path := [], selection := .measure "len" }) "place_back" [win slotsT [7, 8] 4, value 9]
#guard !holds (unwritten { path := [], selection := .all }) "remove_at" [win slotsT [7, 8, 9] 4, number 0]

/-- A ring whose start is stored as a `u8`, which is no value of the type. The
table's own function reads it all the same, and no offset of it selects a slot. -/
def narrow : MT × Owned :=
  (.owned ringT, .agg false 0 (Parts.ofList [some (.int 64 false 2), some (.int 64 false 4), some (byte 0),
    some (.agg false 0 (Parts.ofList (full [7, 8] ++ [none, none])))]))
#guard !σ.typed narrow.2 narrow.1
#guard (table.rowStored "place_back" [narrow, value 9]).isNone
-- So the law needs rows that answer at typed operands alone.
#guard ((filled false).chapterSetting.rowStored "place_back" [narrow, value 9]).isSome &&
  !holds (filled false).chapterSetting "place_back" [narrow, value 9]

/-- Expected window contents and results, independent of the row evaluators. -/
structure Example where
  op : WinOp
  args : List (MT × Owned)
  windows : List Owned
  result : Owned := .unit

def examples : List Example :=
  let w := fun es => win slotsT es 4
  let ring := fun es => win ringT es 4 3
  let inlineT := Ty.prelude "Slots" [Ty.u8] [.lit 4]
  let v := value 9
  [⟨.placeBack, [ring [7, 8], v], [(ring [7, 8, 9]).2], .unit⟩,
   ⟨.takeBack, [ring [7, 8]], [(ring [7]).2], byte 8⟩,
   ⟨.insertAt, [w [7, 8], number 1, v], [(w [7, 9, 8]).2], .unit⟩,
   ⟨.removeAt, [ring [7, 8], number 0], [(ring [8]).2], byte 7⟩,
   ⟨.append, [ring [7], w [8, 9]], [(ring [7, 8, 9]).2, (w []).2], .unit⟩,
   ⟨.splitOff, [ring [7, 8], number 1, w [9]], [(ring [7]).2, (w [9, 8]).2], .unit⟩,
   ⟨.placeFront, [ring [7, 8], v], [(win ringT [9, 7, 8] 4 2).2], .unit⟩,
   ⟨.takeFront, [ring [7, 8]], [(win ringT [8] 4 0).2], byte 7⟩,
   ⟨.clear, [paged [1]], [(paged []).2], .unit⟩,
   ⟨.grow, [boxed (win slotsT [] 0), number 1], [rebox (storage 0 1 0 [none])], .unit⟩,
   ⟨.growPaged, [boxed (paged [1]), number 12],
     [rebox (storage 1 12 0 (some (big 1) :: List.replicate 11 none))], .unit⟩,
   ⟨.freeEmpty, [win inlineT [] 4], [], .unit⟩,
   ⟨.freeEmpty, [boxed (w [])], [], .unit⟩]

#guard windowRows.all fun row => examples.any fun e => e.op.spelling == row.op.spelling
#guard examples.all fun e => σ.rowStored e.op.spelling e.args == some (e.windows, e.result)
#guard (σ.rowStored "free_empty" [win (Ty.prelude "Slots" [Ty.u8] [.lit 4]) [1] 4]).isNone
#guard (σ.rowStored "free_empty" [boxed (win slotsT [1] 4)]).isNone

def frontSlots := [win slotsT [7] 4, value 9]
#guard frontSlots.all (fun o => σ.typed o.2 o.1) && (winPlaceFront.admits [slotsT, Ty.u8]).isNone &&
  (winPlaceFront.eval Layouts.machine [slotsT, Ty.u8] (frontSlots.map (·.2))).isSome
#guard (table.rowStored "place_front" frontSlots).isNone
#guard (table.rowStored "grow" [boxed (win runSlots [] 0), number 1]).isNone

end ChapterRowsTesting
