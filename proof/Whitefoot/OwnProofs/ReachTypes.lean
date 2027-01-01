module

public import Whitefoot.OwnProofs.RowEdit
public import Whitefoot.OwnProofs.ReachRoots

/-!
# The types of roots at a reference into a frozen value

`RowEdit.reachTy` gives a frozen value the type a handle of it names. At every
other root it is the typing it extends (`reachTy_of`), so what a checked walk
reads outside the frozen values is what it read before (`freshFold_closed`,
`fresh_closed`).
-/

@[expose] public section


namespace Kernel.RowEdit

section
variable {Ty : Type} {tc : TypeCells Ty} {s : Store} {rt rt' : Root → Option Ty}

/-! ## A checked walk reads the type of the root it is under -/

theorem address_root {q : Place} (h : rt' q.root = rt q.root) : addressTy tc s rt' q = addressTy tc s rt q := by
  unfold addressTy
  rw [h]

theorem storage_root {q : Place} (h : rt' q.root = rt q.root) : storageAt tc s rt' q = storageAt tc s rt q := by
  unfold storageAt
  rw [address_root h]

theorem wordPos_root {q : Place} (h : rt' q.root = rt q.root) : wordPos tc s rt' q = wordPos tc s rt q := by
  unfold wordPos
  have each : ∀ n, addressTy tc s rt' ⟨q.root, q.path.take n⟩ = addressTy tc s rt ⟨q.root, q.path.take n⟩ :=
    fun _ => address_root h
  simp only [each]

theorem lengthPlace_root {q : Place} (h : rt' q.root = rt q.root) :
    lengthPlace tc s rt' q = lengthPlace tc s rt q := by
  unfold lengthPlace
  have each : ∀ l, storageAt tc s rt' ⟨q.root, l⟩ = storageAt tc s rt ⟨q.root, l⟩ := fun _ => storage_root h
  simp only [each]

variable [DecidableEq Ty]

theorem selectionTyped_root {want : Ty} {z : Sel} (h : rt' z.storage.root = rt z.storage.root) :
    selectionTyped tc s rt' want z = selectionTyped tc s rt want z := by
  cases z with
  | one q =>
    have at_ : addressTy tc s rt' q = addressTy tc s rt q := address_root h
    simp only [selectionTyped, at_]
  | elems b es =>
    have ty : storageAt tc s rt' b.toPlace = storageAt tc s rt b.toPlace := storage_root h
    simp only [selectionTyped, ty]

theorem selectionPlaced_root {want : Ty} {z : Sel} (h : rt' z.storage.root = rt z.storage.root) :
    selectionPlaced tc s rt' want z = selectionPlaced tc s rt want z := by
  unfold selectionPlaced
  rw [selectionTyped_root h]
  cases z with
  | one q =>
    show (_ || (_ && wordPos tc s rt' q)) = (_ || (_ && wordPos tc s rt q))
    rw [wordPos_root (q := q) h]
  | elems => rfl

theorem editTyped_root {c : Ctx Ty} {a : Access} {p : RPlace Ty} (h : rt' a.place.root = rt a.place.root) :
    editTyped c s rt' a p = editTyped c s rt a p := by
  unfold editTyped
  simp only [selectionPlaced_root (tc := c.tc) (s := s) (z := .one a.place) h, address_root (tc := c.tc) (s := s) h,
    storage_root (tc := c.tc) (s := s) (q := ⟨a.place.root, a.place.path.dropLast⟩) h]

theorem slotBase_root {z : Sel} {a : StepR Ty} (h : rt' z.storage.root = rt z.storage.root) :
    slotBase tc s rt' z a = slotBase tc s rt z a := by
  cases z with
  | one q =>
    have ty : storageAt tc s rt' q = storageAt tc s rt q := storage_root h
    have at_ : addressTy tc s rt' q = addressTy tc s rt q := address_root h
    cases a <;> simp only [slotBase, ty, at_]
  | elems b es =>
    have ty : storageAt tc s rt' b = storageAt tc s rt b := storage_root h
    cases a <;> simp only [slotBase, ty]

theorem parentFits_root {z : Sel} {a : StepR Ty} (h : rt' z.storage.root = rt z.storage.root) :
    parentFits tc s rt' z a = parentFits tc s rt z a := by
  have base := slotBase_root (tc := tc) (s := s) (a := a) h
  cases z with
  | one q =>
    have ty : storageAt tc s rt' q = storageAt tc s rt q := storage_root h
    have at_ : addressTy tc s rt' q = addressTy tc s rt q := address_root h
    cases a <;> simp only [parentFits, ty, at_, base]
  | elems b es =>
    have len : ∀ n, lengthPlace tc s rt' (b.below [Layout.lengths, n]) = lengthPlace tc s rt (b.below [Layout.lengths, n]) :=
      fun _ => lengthPlace_root h
    cases a <;> simp only [parentFits, len, base]

theorem freshStep_root {val : Valuation} {z : Sel} {a : StepR Ty} (h : rt' z.storage.root = rt z.storage.root) :
    freshStep tc val s rt' z a = freshStep tc val s rt z a := by
  unfold freshStep
  rw [parentFits_root h]

/-- A checked step is no referent step, and selects what the step does. -/
theorem freshStep_walk {val : Valuation} {z y : Sel} {a : StepR Ty} (h : freshStep tc val s rt z a = some y) :
    a ≠ .deref ∧ ovStep tc val s (some z) a = some y := by
  refine ⟨fun e => ?_, ?_⟩
  · subst e
    cases z <;> simp [freshStep, parentFits] at h
  · unfold freshStep at h
    split at h
    · unfold formationStep at h
      split at h
      · exact h
      · cases h
    · cases h

theorem freshFold_none {val : Valuation} (ss : List (StepR Ty)) :
    ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) (none : Option Sel) = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A checked walk that ends outside every frozen value starts outside them,
and is checked alike by a typing that agrees outside them. -/
theorem freshFold_closed {val : Valuation} (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r) :
    ∀ (ss : List (StepR Ty)) {x y : Sel}, SibsO (some x) → y.inFrozen = false →
      ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt' z a) (some x) = some y →
      x.inFrozen = false ∧ ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) (some x) = some y
  | [], x, y, _, out, h => by
    cases h
    exact ⟨out, rfl⟩
  | a :: ss, x, y, sibs, out, h => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases step : freshStep tc val s rt' x a with
    | none =>
      rw [step, freshFold_none] at h
      cases h
    | some z =>
      rw [step] at h
      obtain ⟨nd, walk⟩ := freshStep_walk step
      have sibs' : SibsO (some z) := fresh_slots sibs step
      obtain ⟨nz, rest⟩ := freshFold_closed agree ss sibs' out h
      have nx : x.inFrozen = false := by
        cases e : x.inFrozen with
        | false => rfl
        | true =>
          rw [ov_step_frozen sibs nd walk (.inl e)] at nz
          cases nz
      refine ⟨nx, ?_⟩
      rw [List.foldl_cons, Option.bind_some, ← freshStep_root (agree _ nx), step]
      exact rest

/-- A checked walk keeps the elements of a selection slots of its base. -/
theorem freshFold_sibs {val : Valuation} :
    ∀ (ss : List (StepR Ty)) {x y : Sel}, SibsO (some x) →
      ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) (some x) = some y → SibsO (some y)
  | [], _, _, sibs, h => by
    cases h
    exact sibs
  | a :: ss, x, y, sibs, h => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases step : freshStep tc val s rt x a with
    | none =>
      rw [step, freshFold_none] at h
      cases h
    | some z =>
      rw [step] at h
      exact freshFold_sibs ss (fresh_slots sibs step) h

/-- The place a checked walk selects from a frozen value lies in one. -/
theorem freshFold_frozen {val : Valuation} {ss : List (StepR Ty)} {x y : Sel}
    (sibs : SibsO (some x)) (inside : x.inFrozen = true)
    (h : ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) (some x) = some y) : y.inFrozen = true := by
  cases e : y.inFrozen with
  | true => rfl
  | false => exact absurd (freshFold_closed (rt := rt) (fun _ _ => rfl) ss sibs e h).1 (by simp [inside])

/-- A written place that a checked resolution takes to a selection outside
every frozen value starts outside them, and is checked alike by a typing that
agrees outside them. -/
theorem fresh_closed {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {y : Sel}
    (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (starts : ∀ x, RowOperands.startSel c (formationStore entry now act p.root) act refs p = some x → SibsO (some x))
    (out : y.inFrozen = false) (h : fresh c val entry now rt' act refs p = some y) :
    fresh c val entry now rt act refs p = some y ∧
      ∀ x, RowOperands.startSel c (formationStore entry now act p.root) act refs p = some x → x.inFrozen = false := by
  unfold fresh at h ⊢
  rw [RowOperands.resolve_split] at h ⊢
  cases start : RowOperands.startSel c (formationStore entry now act p.root) act refs p with
  | none =>
    rw [start, freshFold_none] at h
    cases h
  | some x =>
    rw [start] at h
    obtain ⟨nx, rest⟩ := freshFold_closed agree _ (starts x start) out h
    exact ⟨rest, fun z hz => by cases hz; exact nx⟩

end

end Kernel.RowEdit
