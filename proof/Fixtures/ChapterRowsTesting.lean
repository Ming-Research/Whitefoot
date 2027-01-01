import Whitefoot.ChapterSettingProof.WindowSelection
import Whitefoot.Prelude.StoredOperands
import Whitefoot.ChapterSettingProof.RowWindows
import Whitefoot.Prelude.Boundary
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

open WindowRecords

def operation (name : String) : Option WinOp :=
  (windowRows.find? (·.op.spelling == name)).map (·.op)

def declaredWrites (name : String) := ((operation name).map windowWrites).getD []

def filled (writes : String → List (String × RowRegion) := declaredWrites) : ChapterInput :=
  { input with
    rowOp := fun f => (operation f).map (·.spelling)
    rowWrites := writes
    rowRefs := fun f => ((operation f).map windowRefs).getD [] }

def table : StateSetting := (filled declaredWrites).chapterSetting

theorem records_read : RecordRows table := by
  intro fn name h
  have op : (operation fn).map (·.spelling) = some name := h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp op
  left
  refine ⟨o, rfl, ?_, ?_⟩
  · change ((operation fn).map windowRefs).getD [] = _
    rw [ho]
    rfl
  · change declaredWrites fn = _
    simp [declaredWrites, ho]

theorem records_keep : RowKeeps table ∧ RowChanges table :=
  let leaves := ChapterInput.stored_leaves (I := filled declaredWrites) input_lawful.program
  ⟨rowKeeps_of records_read leaves, rowChanges_of records_read leaves⟩

/-- Control without the state's domain checks. -/
def unchecked : StateSetting :=
  { table with rowStored := fun op os => do
      let row ← windowRows.find? (·.op.spelling == op)
      let r ← row.eval Layouts.machine (← os.mapM fun o => MT.ownedTy? o.1) (os.map (·.2))
      return (r.windows, r.result) }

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
    unchecked.rowStored "grow" os == some ([rebox (storage 0 1 0 [none])], .unit)

def runSlots : Ty := Ty.prelude "Slots" [.run false Ty.u8]
#guard emptyGrowth slotsT && listed "grow" [boxed (win slotsT [] 0), number 1]
#guard emptyGrowth runSlots && (table.element (.owned runSlots)).isNone &&
  !WindowLaws.changesListed unchecked "grow" [boxed (win runSlots [] 0), number 1]

-- The middle operand of split_off is an index. Only the last
-- operand can make this pair fail the element lookup.
#guard input.selectableWindows winSplitOff [slotsT, Ty.u64, ringT]
#guard !input.selectableWindows winSplitOff [slotsT, Ty.u64, runSlots]
#guard input.selectableWindows winGrow [StateCounter.HeaderChanges.boxed slotsT, Ty.u64]
#guard !input.selectableWindows winGrow [StateCounter.HeaderChanges.boxed runSlots, Ty.u64]
#guard input.selectableWindows winGrowPaged [StateCounter.HeaderChanges.boxed pagedT, Ty.u64]

example {row : WindowRow} {ts : List Ty} {vs : List Owned} {out : WinResult}
    (member : row ∈ windowRows) (admitted : (row.admits ts).isSome = true)
    (evaluated : row.eval Layouts.machine ts vs = some out)
    (legal : ∀ t ∈ ts, ∀ w, w = t ∨ boxContent t = some w →
      ∀ pg e, winElem w ≠ some (.run pg e)) :
    input.selectableWindows row ts = true :=
  ChapterInput.selectable_of_eval member admitted evaluated legal

-- Include a consumption before another argument. The theorem must
-- recover the values in the initial store, even for redirected reads.
example {tc : TypeCells Ty} {act : ActId} {r : StrandReach} {s u : Store}
    {ps : List (BoundaryParam Ty)} {hs : List Held} {es : List RowEvent}
    (taken : Prelude.ArgumentSteps tc act r s ps hs es u)
    (apart : placesApart (ps.map fun p => (Place.binding act p.name).redirectBy r.redirect) = true) :
    (ps.map fun p => s.get? ((Place.binding act p.name).redirectBy r.redirect)) = hs.map some :=
  (ChapterInput.argument_reads taken apart).1

-- The types come from the same roots as the saved operands. In
-- particular a reference contributes its referent type in its own slot.
example {sig : EntrySig input.chapterSetting} {a : ArrivalAt input.chapterSetting}
    (met : EntryMeets input.chapterSetting sig a) {os : List (MT × Owned)}
    (read : (entryFrame input.chapterSetting sig a).roots.mapM
      (storeOperand input.chapterSetting a.entry) = some os) :
    os.all (fun x => input.typed x.2 x.1) = true ∧
      os.mapM (fun x => MT.ownedTy? x.1) =
        some ((entryFrame input.chapterSetting sig a).roots.map fun p => Prelude.actualType p.ty) :=
  ChapterInput.entry_operand_types met read

-- The consuming case has no retained window. Check the empty list
-- and the result separately from the optional rowExecuted test.
example {c : Prelude.LinkedSites} {inputs : Inputs} {apps : List Prelude.Application}
    {i : Nat} {app : Prelude.Application} {sel : Prelude.Specialization}
    (linked : Prelude.sourceDefinitions input.inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : Prelude.specializationOf app.name app.types app.consts input.inv = some sel)
    (free : sel.fn.name = "free_empty")
    {act : ActId} {reach : StrandReach} {s t : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (Prelude.suppliedPt i) act) s [] = .ok t es ctl)
    {d : DeclaredFn input.chapterSetting} {a : ArrivalAt input.chapterSetting}
    (decl : sel.declared input.chapterSetting some = some d)
    (met : EntryMeets input.chapterSetting (d.sig app.id) a)
    (bindings : ∀ e ∈ (entryFrame input.chapterSetting (d.sig app.id) a).roots,
      s.get? ((Place.binding act e.name).redirectBy reach.redirect) = some e.held) :
    storeGives input.chapterSetting "free_empty" a.entry
      (entryFrame input.chapterSetting (d.sig app.id) a).roots = some ([], .unit) :=
  (ChapterInput.linked_free_stored linked index chosen free ran decl met bindings).1

-- What it says of the elements and the words of a real window.
def spared (op x : String) (w : MT × Owned) : List Int × List String := WindowLaws.spared table op x w.1 w.2
#guard spared "place_back" "window" (win ringT [7, 8] 4 3) == ([0, 1], ["cap", "head"])
#guard spared "take_back" "window" (win ringT [7, 8, 9] 4 3) == ([0, 1], ["cap", "head"])
#guard spared "split_off" "destination" (win slotsT [5, 6] 4) == ([0, 1], ["cap"])

-- An effect row that leaves out what the row writes breaks it: the length, and the slot appended to.
def unwritten (r : RowRegion) : StateSetting :=
  (filled fun f => (declaredWrites f).filter fun e => e.2 != r).chapterSetting
#guard !holds (unwritten { path := [], selection := .measure "len" }) "place_back" [win slotsT [7, 8] 4, value 9]
#guard !holds (unwritten { path := [], selection := .window "filled" }) "remove_at" [win slotsT [7, 8, 9] 4, number 0]

/-- A ring whose start is stored as a `u8`, which is no value of the type. The
table's own function reads it all the same, and no offset of it selects a slot. -/
def narrow : MT × Owned :=
  (.owned ringT, .agg false 0 (Parts.ofList [some (.int 64 false 2), some (.int 64 false 4), some (byte 0),
    some (.agg false 0 (Parts.ofList (full [7, 8] ++ [none, none])))]))
#guard !σ.typed narrow.2 narrow.1
#guard (table.rowStored "place_back" [narrow, value 9]).isNone
-- So the law needs rows that answer at typed operands alone.
#guard (unchecked.rowStored "place_back" [narrow, value 9]).isSome &&
  !holds unchecked "place_back" [narrow, value 9]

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

/-- The old prefix wraps at slot three. Vary only a retained element,
and check the complete outputs in reference order. -/
private def retained (x : Int) : List Example :=
  let ring := fun es => win ringT es 4 3
  let src := fun es => win slotsT es 4
  [⟨.placeBack, [ring [x, 8], value 9], [(ring [x, 8, 9]).2], .unit⟩,
   ⟨.takeBack, [ring [x, 8]], [(ring [x]).2], byte 8⟩,
   ⟨.append, [ring [x], src [8, 9]], [(ring [x, 8, 9]).2, (src []).2], .unit⟩,
   ⟨.splitOff, [src [7, 8, 9], number 1, ring [x]], [(src [7]).2, (ring [x, 8, 9]).2], .unit⟩]

private def answers (e : Example) (windows : List Owned) : Bool :=
  table.rowStored e.op.spelling e.args == some (windows, e.result)

#guard (retained 5).length == 4 && (retained 6).length == 4
#guard ((retained 5).zip (retained 6)).all fun (a, b) =>
  answers a a.windows && answers b b.windows && a.result == b.result
#guard ((retained 5).zip (retained 6)).all fun (a, b) => !answers a b.windows
#guard (retained 5).all fun e => e.windows.length != 2 || !answers e e.windows.reverse

#guard table.rowStored "grow" [boxed (win slotsT [73] 3), number 9] ==
  some ([(boxed (win slotsT [73] 9)).2], .unit)
#guard (table.rowStored "grow" [boxed (win slotsT [73] 3), number 2]).isNone
#guard (table.rowStored "place_front" [win ringT [1, 2] 2 1, value 3]).isNone
#guard (table.rowStored "take_front" [win ringT [] 2]).isNone

def frontSlots := [win slotsT [7] 4, value 9]
#guard frontSlots.all (fun o => σ.typed o.2 o.1) && (winPlaceFront.admits [slotsT, Ty.u8]).isNone &&
  (winPlaceFront.eval Layouts.machine [slotsT, Ty.u8] (frontSlots.map (·.2))).isSome
#guard (table.rowStored "place_front" frontSlots).isNone
#guard (table.rowStored "grow" [boxed (win runSlots [] 0), number 1]).isNone

/-- Read both lists from a real specialization, independently of the
lists used by the preservation proof. -/
def matchesRecord (e : Example) (refs : List (String × Nat)) (writes : List (String × RowRegion)) : Bool :=
  let name := e.op.spelling
  let read := do
    let ts ← e.args.mapM fun p => MT.ownedTy? p.1
    let app ← Prelude.specializationOf name (← Prelude.operandTypes name ts)
    let positions := app.fn.boundary.params.zipIdx.filterMap fun (p, i) =>
      if p.mode == .owned then none else some (p.name, i)
    return (positions, ← app.writes)
  read == some (refs, writes)

-- Preserve the order of names even when two operands have the same
-- type. The middle operand of split_off is a value between references.
def declaredOrder (e : Example) : Option (List (String × Ty)) := do
  let name := e.op.spelling
  let ts ← e.args.mapM fun p => MT.ownedTy? p.1
  let app ← Prelude.specializationOf name (← Prelude.operandTypes name ts)
  let d ← app.declared input.chapterSetting some
  return (d.sig name).params.map fun p => (p.1, Prelude.actualType p.2.1)

#guard examples.any fun e => e.op == .splitOff &&
  ((declaredOrder e).map (List.map Prod.snd) == some [ringT, Ty.u64, slotsT])
#guard examples.any fun e => e.op == .append &&
  declaredOrder e == some [("destination", ringT), ("source", slotsT)]

example {sel : Prelude.Specialization} {d : DeclaredFn input.chapterSetting}
    {a : ArrivalAt input.chapterSetting} {name : String}
    (decl : sel.declared input.chapterSetting some = some d)
    (met : EntryMeets input.chapterSetting (d.sig name) a) :
    ((entryFrame input.chapterSetting (d.sig name) a).roots.map fun p =>
      (p.name, Prelude.actualType p.ty)) = sel.fn.boundary.params.map fun p => (p.name, p.type) :=
  ChapterInput.entry_operand_order decl met

#guard examples.all fun e => matchesRecord e (windowRefs e.op) (windowWrites e.op)
#guard examples.any fun e => e.op == .splitOff &&
  !matchesRecord e [("source", 2), ("destination", 0)] (windowWrites e.op)
#guard examples.any fun e => e.op == .insertAt &&
  !matchesRecord e (windowRefs e.op) (windowWrites e.op).reverse
#guard examples.any fun e => e.op == .removeAt &&
  !matchesRecord e (windowRefs e.op) [("window", { path := [], selection := .all }),
    ("window", { path := [], selection := .measure "len" })]

#guard !σ.rowQuery (rowKeyOf "cvt.defined" ["u8"])
#guard ({ input with constructed := fun _ _ => some (rebox (byte 3)) } : ChapterInput).rowStored
  "box_new u8" [value 3] == some ([], rebox (byte 3))

end ChapterRowsTesting
