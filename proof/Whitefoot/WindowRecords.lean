module

public import Whitefoot.StateCode
public import Whitefoot.OpTable

/-!
# The reference operands and writes of window records

PRE-1 gives the order of operands and of effect entries. OP-17 returns
windows in reference order, omitting value operands. The two orders differ
at split_off, whose index lies between the source and destination.
-/

@[expose] public section


namespace Kernel.WindowRecords

/-- Each returned window's formal and zero-based operand position. -/
def windowRefs : WinOp → List (String × Nat)
  | .freeEmpty => []
  | .grow | .growPaged => [("cell", 0)]
  | .append => [("destination", 0), ("source", 1)]
  | .splitOff => [("source", 0), ("destination", 2)]
  | .placeBack | .takeBack | .insertAt | .removeAt | .placeFront | .takeFront | .clear => [("window", 0)]

/-- The declared writes, before STATE-3 restricts them to changed places. -/
def windowWrites (op : WinOp) : List (String × RowRegion) :=
  let atRoot := fun (x : String) (s : SRowSelection) => ((x, { path := [], selection := s }) : String × RowRegion)
  let len := fun x => atRoot x (.measure "len")
  let part := fun x w => atRoot x (.window w)
  let source := [part "source" "filled", len "source"]
  let destination := [part "destination" "free", len "destination"]
  match op with
  | .placeBack => [len "window", part "window" "next"]
  | .takeBack => [part "window" "last", len "window"]
  | .insertAt => [part "window" "filled", len "window", part "window" "next"]
  | .removeAt | .clear => [part "window" "filled", len "window"]
  | .append => destination ++ source
  | .splitOff => source ++ destination
  | .grow | .growPaged => [atRoot "cell" .whole]
  | .placeFront | .takeFront => [atRoot "window" .whole]
  | .freeEmpty => []

def writes (op : WinOp) (x : String) : List RowRegion :=
  (windowWrites op).filterMap fun (y, r) => if y == x then some r else none

def changes (op : WinOp) (x : String) : List ChangedPlace :=
  (changedPlaces op.spelling (windowWrites op)).filterMap fun (y, r) => if y == x then r.changed [] else none

/-- The reader identifies each record, or a construction returning no windows. -/
def RecordRows (σ : StateSetting) : Prop :=
  ∀ fn name, σ.rowOp fn = some name →
    (∃ op : WinOp, name = op.spelling ∧ σ.rowRefs fn = windowRefs op ∧ σ.rowWrites fn = windowWrites op) ∨
    (∀ os ws r, σ.rowStored name os = some (ws, r) → ws = [])

/-- OP-17's obligations at one output window, independent of function lookup.
A whole write has no spared observations, but still owes the overlay law. -/
def StoredLeaves (σ : StateSetting) : Prop :=
  ∀ (op : WinOp) (x : String) (os : List (σ.Ty × Owned)) (ws : List Owned) (r a b : Owned) (k i : Nat)
    (ty : σ.Ty),
  σ.rowStored op.spelling os = some (ws, r) → (windowRefs op)[k]? = some (x, i) →
  os[i]? = some (ty, a) → ws[k]? = some b →
  headerOverlay σ false a b ty (changes op x) = b ∧
  ((∀ row ∈ writes op x, row ≠ { path := [], selection := .whole, suffix := [] }) →
  (a.tag?.isSome = true ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount) ∧
  (∀ (c : Owned) (q : LayoutQuery), c.tag? = a.tag? → c.partCount = a.partCount → ∀ d ∈ layoutPaths σ ty c q,
    rowsSpare σ (writes op x) ty a d = true → a.at? d = b.at? d) ∧
  (∀ (s : ObservationStep) (p q : Path) (el el' : σ.Ty), s.part σ a ty = some (p, el) →
    s.part σ b ty = some (q, el') → rowsSpare σ (writes op x) ty a p = true → a.at? p = b.at? q) ∧
  ∀ (z n n' : Int), (σ.element ty).isSome = true → σ.measure ty "len" a = some n → σ.measure ty "len" b = some n' →
    0 ≤ z → z < n → z < n' → (σ.slot ty a z).isSome = true ∧ (σ.slot ty b z).isSome = true)

variable {σ : StateSetting}

theorem rowKeeps_of (records : RecordRows σ) (leaves : StoredLeaves σ) : RowKeeps σ := by
  intro fn name x os ws r a b k i ty hop stored ref input output
  rcases records fn name hop with ⟨op, rfl, refs, rows⟩ | empty
  · rw [refs] at ref
    unfold StateSetting.writesOf
    rw [rows]
    exact (leaves op x os ws r a b k i ty stored ref input output).2
  · rw [empty os ws r stored] at output
    simp at output

theorem rowChanges_of (records : RecordRows σ) (leaves : StoredLeaves σ) : RowChanges σ := by
  intro fn name x os ws r a b k i ty hop stored ref input output
  rcases records fn name hop with ⟨op, rfl, refs, rows⟩ | empty
  · rw [refs] at ref
    unfold StateSetting.changesOf StateSetting.rowChanges
    rw [hop, rows]
    exact (leaves op x os ws r a b k i ty stored ref input output).1
  · rw [empty os ws r stored] at output
    simp at output

end Kernel.WindowRecords
