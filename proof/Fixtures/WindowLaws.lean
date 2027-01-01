import Fixtures.HeaderFactsTesting
import Fixtures.CallPremisesTesting
import Fixtures.SourcedReads

/-!
# The laws on windows, runs and rows, evaluated (TYPE-12, WIN-1, WIN-2, OP-17)

`StateLaws` states where a run's elements lie (`run_slots`), when two contents
have an element in one slot (`slots_aligned`, `support_beside_len`), that the
length only bounds the offsets (`slot_within_both`), what the named parts of a window hold
(`window_parts`) and what an operation table row leaves as it was
(`row_keeps`, `row_changes`). Each is evaluated here on windows of each kind and refuses a
setting that breaks it. The last part is the condition that a range's elements
hold values (`ElementsHeld`).
-/

namespace WindowLaws

open Kernel RelProbe StateProbe
open HeaderFactsTesting.Windows (Kind readsOf)

def offs : List Int := [-1, 0, 1, 2, 3, 4, 5]

/-! ## The slot of an offset -/

/-- `run_slots`, on a type whose values are `ws`. -/
def runSlots (σ : StateSetting) (tc : TypeCells σ.Ty) (ty : σ.Ty) (ws : List Owned) : Bool :=
  (((tc.rangeKind ty).isNone && tc.pageSize ty == 0 && !tc.segmented ty) || ws.isEmpty ||
      σ.slotsPath ty == [Layout.slots]) &&
    ((tc.rangeKind ty).isNone ||
      ((ws.all fun w => offs.all fun z => (σ.slot ty w z).all fun i => Int.ofNat i == z) &&
        [0, 1, 3].all fun h => [1, 4, 8].all fun c => (List.range 6).all fun j => (tc.subscript ty).slot h c j == j))

/-- `slots_aligned`, on every two of `ws`. -/
def aligned (σ : StateSetting) (ty : σ.Ty) (ws : List Owned) : Bool :=
  ws.all fun a => ws.all fun b => a.tag? != b.tag? || a.partCount != b.partCount ||
    offs.all fun i => offs.all fun z =>
      !((σ.layoutSupport ty a (.slot i)).all fun d => a.at? d == b.at? d) ||
        match σ.slot ty a i, σ.slot ty b z with
        | some p, some q => (p == q) == (i == z)
        | _, _ => true

/-- `support_beside_len`. -/
def besideLen (σ : StateSetting) (ty : σ.Ty) (ws : List Owned) : Bool :=
  ws.all fun a => offs.all fun z => (σ.measurePath ty a "len").all fun p =>
    (σ.layoutSupport ty a (.slot z)).all (pathsApart p)

/-- `slot_within_both`, on every two of `ws`. -/
def withinBoth (σ : StateSetting) (ty : σ.Ty) (ws : List Owned) : Bool :=
  ws.all fun a => ws.all fun b => a.tag? != b.tag? || a.partCount != b.partCount ||
    match σ.measure ty "len" a, σ.measure ty "len" b with
    | some n, some n' => offs.all fun z => !(decide (z < n) && decide (z < n')) ||
        !((σ.layoutSupport ty a (.slot z)).all fun d => a.at? d == b.at? d) || σ.slot ty a z == σ.slot ty b z
    | _, _ => true

/-- The windows of `HeaderFactsTesting`, with two more lengths at the start and
the capacity of the third. -/
def windows : List Owned :=
  HeaderFactsTesting.Windows.windows ++ [HeaderFactsTesting.Windows.window [5] 4 3, HeaderFactsTesting.Windows.window [5, 6] 4 3]

def layout (k : Kind) : StateSetting := HeaderFactsTesting.Windows.setting k (readsOf k)

/-- The cells of a window that forms ranges of the kind `mode`. -/
def cellsOf (k : Kind) (mode : Option RangeKind) : TypeCells T :=
  { StateCounter.arrayCells with
    rangeKind := fun _ => mode
    pageSize := fun _ => if k == .paged then 4 else 0
    subscript := fun _ => { injective := true, reads := k == .ring, slot := fun h c i => if k == .ring then (h + i) % c else i } }

#guard runSlots (layout .plain) (cellsOf .plain (some .contiguous)) (T.arr u64) windows
#guard runSlots (layout .paged) (cellsOf .paged (some .run)) (T.arr u64) windows
#guard runSlots (layout .ring) (cellsOf .ring none) (T.arr u64) windows
-- The type of the run a range refers to forms ranges and is no value's: the law
-- leaves its elements where they are, and asks its offsets to be its slots.
def runOf (slot : Int → Nat) : StateSetting :=
  { layout .plain with listedLayout := fun _ => none, slotsPath := fun _ => [], slot := fun _ _ z => if 0 ≤ z then some (slot z) else none }
#guard runSlots (runOf Int.toNat) (cellsOf .plain (some .contiguous)) (T.arr u64) []
#guard !runSlots (runOf Int.toNat) (cellsOf .plain (some .contiguous)) (T.arr u64) windows
-- A ring said to form ranges.
#guard !runSlots (layout .ring) (cellsOf .ring (some .contiguous)) (T.arr u64) windows
-- A window with its slots elsewhere, for each kind of run.
def moved (k : Kind) : StateSetting := { layout k with listedLayout := fun _ => none, slotsPath := fun _ => [7] }
#guard !runSlots (moved .plain) (cellsOf .plain (some .contiguous)) (T.arr u64) windows
#guard !runSlots (moved .paged) (cellsOf .paged none) (T.arr u64) windows
#guard !runSlots (moved .plain) { cellsOf .plain none with segmented := fun _ => true } (T.arr u64) windows

#guard [Kind.plain, .ring, .paged].all fun k => aligned (layout k) (T.arr u64) windows && besideLen (layout k) (T.arr u64) windows
-- The ring's windows of one start and capacity and other lengths are compared.
#guard ((layout .ring).slot (T.arr u64) (windows.getD 2 .unit) 1, (layout .ring).slot (T.arr u64) (windows.getD 5 .unit) 1) == (some 0, some 0)
-- A ring whose support leaves out its start, and one whose support has the length.
def supported (ps : List Path) : StateSetting := { layout .ring with layoutSupport := fun _ _ _ => ps }
#guard !aligned (supported [[Layout.cap]]) (T.arr u64) windows
#guard !besideLen (supported [[Layout.len], [Layout.cap], [Layout.head]]) (T.arr u64) windows
#guard [Kind.plain, .ring, .paged].all fun k => withinBoth (layout k) (T.arr u64) windows
#guard windows.all fun w => ((layout .ring).measurePath (T.arr u64) w "len").isSome && ((layout .ring).measure (T.arr u64) "len" w).isSome
-- Offsets counted from the last element back.
#guard !withinBoth { layout .plain with listedLayout := fun _ => none, slot := fun ty w z => ((layout .plain).measure ty "len" w).map fun n => (n - 1 - z).toNat }
  (T.arr u64) windows

/-! ## The parts of a window, and what a row leaves as it was -/

open StateCounter.CallValues (records paramsOf tableTy)
open StateCounter.CallPremisesTesting (formals)
open StateCounter.HeaderChanges (window cell ringTy slotsTy)

/-- The records' setting with the slots of a ring, or of a plain window. Each
row runs by the operation table's own function. -/
def rows (ring : Bool) : StateSetting :=
  { formals with
    listedLayout := fun _ => none
    slot := fun (t : T) w z => match t with
      | .arr _ => do
        let n ← natAt? w [Layout.len]
        let c ← natAt? w [Layout.cap]
        let h ← natAt? w [Layout.head]
        guard (0 ≤ z ∧ z.toNat < n)
        return if ring then (h + z.toNat) % c else z.toNat
      | _ => none
    layoutSupport := fun (t : T) _ q => match t, q with
      | .arr _, .slot _ => if ring then [[Layout.cap], [Layout.head]] else []
      | _, _ => []
    rowSlots := fun _ w sel _ => do
      let n ← natAt? w [Layout.len]
      let c ← natAt? w [Layout.cap]
      let h ← natAt? w [Layout.head]
      let at_ := fun (part : WinPart) => (partOffsets part n c).map fun i => if ring then (h + i) % c else i
      match sel with
      | .all | .window "filled" => some (at_ .filled)
      | .window "next" => some (at_ .next)
      | .window "last" => some (at_ .last)
      | .window "free" => some (at_ .free)
      | _ => none
    rowStored := fun op operands => do
      let (row, _) ← records.lookup op
      let ty := fun (t : T) => match t with
        | .arr _ => some (if ring || op == "place_front" || op == "take_front" then ringTy else slotsTy)
        | t => tableTy op t
      let r ← row.eval Layouts.machine (← operands.mapM fun o => ty o.1) (operands.map (·.2))
      some (r.windows, r.result) }

/-- `window_parts`, on the values `ws`. -/
def partsApart (σ : StateSetting) (ty : σ.Ty) (ws : List Owned) : Bool :=
  ws.all fun w => ["next", "free", "last"].all fun part =>
    (σ.rowSlots ty w (.window part) fun _ => none).all fun ks => offs.all fun z =>
      (σ.slot ty w z).all fun k => !ks.contains k || (part == "last" && σ.measure ty "len" w == some (z + 1))

/-- The offsets and the measures the record `op` leaves the window of its
parameter `x` by `row_keeps`, `a` being the window before. -/
def spared (σ : StateSetting) (op x : String) (ty : σ.Ty) (a : Owned) : List Int × List String :=
  let free := rowsSpare σ (σ.writesOf op x) ty a
  (offs.filter fun z => ((ObservationStep.index z).part σ a ty).any fun p => free p.1,
    ["len", "cap", "head"].filter fun m =>
      let ds := layoutPaths σ ty a (.measure m)
      !ds.isEmpty && ds.all free)

/-- What `row_keeps` says of a window the row does not write whole, `a` before
and `b` after. The words are those a lookup reads in `a` and in each content of
its variant and number of parts among `cs`. -/
def keptWindow (σ : StateSetting) (op x : String) (ty : σ.Ty) (a b : Owned) (cs : List Owned := []) : Bool :=
  let free := rowsSpare σ (σ.writesOf op x) ty a
  let words := (a :: cs.filter fun c => c.tag? == a.tag? && c.partCount == a.partCount).flatMap fun c =>
    (offs.map LayoutQuery.slot ++ ["len", "cap", "head"].map LayoutQuery.measure).flatMap (layoutPaths σ ty c)
  let part := fun w z => (ObservationStep.index z).part σ w ty
  (σ.writesOf op x).any (fun row => row.path.isEmpty && row.selection == .whole && row.suffix.isEmpty) ||
    (a.tag?.isSome && a.tag? == b.tag? && a.partCount == b.partCount &&
      (words.all fun d => !free d || a.at? d == b.at? d) &&
      (offs.all fun z => match part a z, part b z with
        | some (p, _), some (q, _) => !free p || a.at? p == b.at? q
        | _, _ => true) &&
      match σ.measure ty "len" a, σ.measure ty "len" b with
      | some n, some n' => offs.all fun z => !(0 ≤ z && z < n && z < n') || ((σ.slot ty a z).isSome && (σ.slot ty b z).isSome)
      | _, _ => true)

/-- `row_keeps` at the operands `os`, where the row gives windows. -/
def keeps (σ : StateSetting) (op : String) (os : List (σ.Ty × Owned)) : Bool :=
  match σ.rowStored op os with
  | none => false
  | some (ws, _) => (σ.rowRefs op).zipIdx.all fun ((x, i), k) =>
    match os[i]?, ws[k]? with
    | some (ty, a), some b => keptWindow σ op x ty a b windows
    | _, _ => false

/-- A window of the elements `es`, whose start is 2 where it is a ring. -/
def win (ring : Bool) (es : List Int) (cap : Nat) : Owned := window (es.map u) cap (if ring then 2 else 0)

/-- Each record of a window with operands its row admits. -/
def calls (ring : Bool) : List (String × List (T × Owned)) :=
  let w := fun es cap => (T.arr u64, win ring es cap)
  let n := fun (z : Int) => (u64, u z)
  [("place_back", [w [7, 8] 3, n 9]), ("take_back", [w [7, 8, 9] 4]), ("insert_at", [w [7, 8] 4, n 1, n 9]),
   ("remove_at", [w [7, 8, 9] 4, n 0]), ("append", [w [7, 8] 4, w [5] 3]), ("split_off", [w [7, 8, 9] 4, n 1, w [5] 4]),
   ("clear", [w [7, 8] 3])] ++
  if ring then [("place_front", [w [7, 8] 3, n 9]), ("take_front", [w [7, 8] 3])] else []

#guard [false, true].all fun ring =>
  partsApart (rows ring) (T.arr u64) ([([], 2), ([7], 4), ([7, 8, 9], 4), ([7, 8, 9], 3)].map fun (es, cap) => win ring es cap)
-- `next` at a slot that holds an element.
#guard !partsApart { rows false with rowSlots := fun _ _ _ _ => some [0] } (T.arr u64) [win false [7] 4]

#guard [false, true].all fun ring => (calls ring).all fun (op, os) => keeps (rows ring) op os
#guard keeps (rows false) "grow" [(T.pair, cell [7, 8] 2), (u64, u 5)]

-- What it says: every element an appending or a taking row leaves, and nothing of a window written whole.
def says (ring : Bool) (op x : String) (es : List Int) (cap : Nat) : List Int × List String :=
  spared (rows ring) op x (T.arr u64) (win ring es cap)
#guard [false, true].all fun ring =>
  says ring "place_back" "w" [7, 8] 3 == ([0, 1], ["cap", "head"]) &&
  says ring "take_back" "w" [7, 8, 9] 4 == ([0, 1], ["cap", "head"]) &&
  says ring "append" "dst" [7, 8] 4 == ([0, 1], ["cap", "head"]) &&
  says ring "append" "src" [5] 3 == ([], ["cap", "head"]) &&
  says ring "insert_at" "w" [7, 8] 4 == ([], ["cap", "head"]) &&
  says ring "take_front" "w" [7, 8] 3 == ([], [])

-- A row that changes an element its record's effect row does not write.
def writesFirst (ring : Bool) : StateSetting :=
  { rows ring with
    rowStored := fun op os => ((rows ring).rowStored op os).map fun (ws, r) =>
      (ws.map fun w => (w.setAt [Layout.slots, if ring then 2 else 0] (some (u 99))).getD w, r) }
#guard [false, true].all fun ring => !keeps (writesFirst ring) "place_back" [(T.arr u64, win ring [7, 8] 3), (u64, u 9)]
-- One that changes the capacity.
def recaps : StateSetting :=
  { rows false with
    rowStored := fun op os => ((rows false).rowStored op os).map fun (ws, r) =>
      (ws.map fun w => (w.setAt [Layout.cap] (some (u 99))).getD w, r) }
#guard !keeps recaps "place_back" [(T.arr u64, win false [7, 8] 3), (u64, u 9)]
-- One that gives a window of another variant, and one after which no offset selects a slot.
def retags : StateSetting :=
  { rows false with
    rowStored := fun op os => ((rows false).rowStored op os).map fun (ws, r) =>
      (ws.map fun w => match w with
        | .agg h t ps => .agg h (t + 1) ps
        | w => w, r) }
#guard !keeps retags "place_back" [(T.arr u64, win false [7, 8] 3), (u64, u 9)]
def loses : StateSetting :=
  { rows false with listedLayout := fun _ => none, slot := fun ty w z => if natAt? w [Layout.len] == some 3 then none else (rows false).slot ty w z }
#guard !keeps loses "place_back" [(T.arr u64, win false [7, 8] 3), (u64, u 9)]
-- The two windows of a row taken for each other.
def crossed : StateSetting := { rows false with rowRefs := fun f => ((rows false).rowRefs f).reverse }
#guard !keeps crossed "append" [(T.arr u64, win false [7, 8] 4), (T.arr u64, win false [5] 3)]

/-! ## The places a row changes -/

/-- Whether each window the row gives at the operands `os` is the one before
with the places its record changes (`rowChanges`) taken from the new one. -/
def changesListed (σ : StateSetting) (op : String) (os : List (σ.Ty × Owned)) : Bool :=
  match σ.rowStored op os with
  | none => false
  | some (ws, _) => (σ.rowRefs op).zipIdx.all fun ((x, i), k) =>
    match os[i]?, ws[k]? with
    | some (ty, a), some b => headerOverlay σ false a b ty (σ.changesOf op x) == b
    | _, _ => false

#guard [false, true].all fun ring => (calls ring).all fun (op, os) => changesListed (rows ring) op os
#guard changesListed (rows false) "grow" [(T.pair, cell [7, 8] 2), (u64, u 5)]

-- A row that changes the capacity, which its record does not list.
#guard !changesListed recaps "place_back" [(T.arr u64, win false [7, 8] 3), (u64, u 9)]
-- A growth that changes an element.
def regrows : StateSetting :=
  { rows false with
    rowStored := fun op os => ((rows false).rowStored op os).map fun (ws, r) =>
      (ws.map fun w => (w.setAt [0, Layout.slots, 0] (some (u 99))).getD w, r) }
#guard !changesListed regrows "grow" [(T.pair, cell [7, 8] 2), (u64, u 5)]

/-! ## The elements of a range hold values -/

/-- Whether a range of `xs` with the elements at `slots` is read through, `xs`
holding one element and two empty slots. -/
def readable (slots : List Nat) (first : Owned := u 5) : Bool :=
  let s := storeOf [("xs", .owned (window [first] 3))]
  let es := slots.map fun i => (⟨rootOf "xs", [Layout.slots, i]⟩ : Place)
  SourcedReads.heldRead StateCounter.cx s (projectRange s es) (T.arr u64) (.range (pl "xs").run es [])

#guard readable [0] && readable []
-- An element with no value, and one of another type.
#guard !readable [1] && !readable [0, 1]
#guard !readable [0] (.int 8 false 5)

end WindowLaws
