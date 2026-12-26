import Whitefoot.OwnProofs.RowEdit

/-!
# The types of roots at a reference into a frozen value

`RowEdit.reachTy` gives a frozen value the type a handle of it names. At every
other root it is the typing it extends (`reachTy_of`), so what a checked walk
reads outside the frozen values is what it read before (`freshFold_closed`).
More handles type more frozen values and none otherwise (`reachTy_append`), and
what is typed stays so (`Extends`).
-/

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

/-- The place a checked walk selects from a frozen value lies in one. -/
theorem freshFold_frozen {val : Valuation} {ss : List (StepR Ty)} {x y : Sel}
    (sibs : SibsO (some x)) (inside : x.inFrozen = true)
    (h : ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) (some x) = some y) : y.inFrozen = true := by
  cases e : y.inFrozen with
  | true => rfl
  | false => exact absurd (freshFold_closed (rt := rt) (fun _ _ => rfl) ss sibs e h).1 (by simp [inside])

/-! ## A typing that types more roots -/

/-- Whether a typing gives each root the type another gives it. -/
def Extends (rt rt' : Root → Option Ty) : Prop := ∀ r t, rt r = some t → rt' r = some t

omit [DecidableEq Ty] in
theorem Extends.root (more : Extends rt rt') (r : Root) : rt r = none ∨ rt' r = rt r := by
  cases h : rt r with
  | none => exact .inl rfl
  | some t => exact .inr (more r t h)

omit [DecidableEq Ty] in
theorem Extends.of_eq (same : ∀ r, rt' r = rt r) : Extends rt rt' := fun r t h => (same r).trans h

omit [DecidableEq Ty] in
/-- More handles type no root otherwise: the first that names an object is read. -/
theorem reachTy_append (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (ks more : List Place) :
    Extends (reachTy tc s rt ks) (reachTy tc s rt (ks ++ more)) := by
  intro r t h
  cases r with
  | frozen o =>
    simp only [reachTy, contentTy, List.filterMap_append, List.findSome?_append] at h ⊢
    rw [h]
    rfl
  | _ => exact h

omit [DecidableEq Ty] in
theorem Extends.trans {rt'' : Root → Option Ty} (more : Extends rt rt') (rest : Extends rt' rt'') : Extends rt rt'' :=
  fun r t h => rest r t (more r t h)

omit [DecidableEq Ty] in
theorem Extends.isSome (more : Extends rt rt') {r : Root} (h : (rt r).isSome = true) : (rt' r).isSome = true := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [more r t ht]
  rfl

omit [DecidableEq Ty] in
theorem address_none {q : Place} (h : rt q.root = none) : addressTy tc s rt q = none := by
  unfold addressTy
  rw [h]
  rfl

omit [DecidableEq Ty] in
theorem storage_none {q : Place} (h : rt q.root = none) : storageAt tc s rt q = none := by
  unfold storageAt
  rw [address_none h]
  rfl

omit [DecidableEq Ty] in
/-- A place under a root of no type gives no handle. -/
theorem handleHead_none {q : Place} (h : rt q.root = none) : handleHead tc s rt q = none := by
  unfold handleHead
  rw [address_none h]
  cases s.get? q with
  | none => rfl
  | some v =>
    cases v with
    | owned o => cases o <;> rfl
    | _ => rfl

omit [DecidableEq Ty] in
/-- The typing at recorded handles is unchanged where the frozen values are, and
every typed root. -/
theorem reachTy_typed {u : Store} (frozen : u.frozenRoots = s.frozenRoots)
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r) (hs : List Place) :
    reachTy tc u rt hs = reachTy tc s rt hs := by
  funext r
  refine reachTy_kept frozen (fun q _ => ?_) fun _ => rfl
  cases h : rt q.root with
  | none => rw [handleHead_none h, handleHead_none h]
  | some t => exact handleHead_root (same _ (by rw [h]; rfl)) rfl

omit [DecidableEq Ty] in
/-- Every root typed through recorded handles is unchanged where the frozen
values are, and every root typed without. -/
theorem reach_same {u : Store} (frozen : u.frozenRoots = s.frozenRoots)
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r) {hs : List Place} (r : Root)
    (typed : (reachTy tc s rt hs r).isSome = true) : u.root? r = s.root? r := by
  cases r with
  | frozen o => exact frozen_root frozen o
  | _ => exact same _ typed

omit [DecidableEq Ty] in
theorem word_none {q : Place} (h : rt q.root = none) : wordPos tc s rt q = false := by
  unfold wordPos
  rw [List.any_eq_false]
  intro n _
  have at_ : addressTy tc s rt ⟨q.root, q.path.take n⟩ = none := address_none h
  simp [at_]

omit [DecidableEq Ty] in
theorem length_none {q : Place} (h : rt q.root = none) : lengthPlace tc s rt q = false := by
  unfold lengthPlace
  split
  · rename_i n i above _
    have at_ : storageAt tc s rt ⟨q.root, above.reverse⟩ = none := storage_none h
    simp [at_]
  · rfl

omit [DecidableEq Ty] in
theorem addressTy_more (more : Extends rt rt') {q : Place} {t : Ty} (h : addressTy tc s rt q = some t) :
    addressTy tc s rt' q = some t := by
  rcases more.root q.root with none_ | same
  · rw [address_none none_] at h
    cases h
  · rw [address_root same]
    exact h

theorem selectionTyped_more (more : Extends rt rt') {want : Ty} {z : Sel}
    (h : selectionTyped tc s rt want z = true) : selectionTyped tc s rt' want z = true := by
  rcases more.root z.storage.root with none_ | same
  · cases z with
    | one q =>
      have at_ : addressTy tc s rt q = none := address_none none_
      simp [selectionTyped, at_] at h
    | elems b es =>
      have at_ : storageAt tc s rt b.toPlace = none := storage_none none_
      simp [selectionTyped, at_] at h
  · rw [selectionTyped_root same]
    exact h

theorem selectionPlaced_more (more : Extends rt rt') {want : Ty} {z : Sel}
    (h : selectionPlaced tc s rt want z = true) : selectionPlaced tc s rt' want z = true := by
  rcases more.root z.storage.root with none_ | same
  · unfold selectionPlaced at h ⊢
    cases typed : selectionTyped tc s rt want z with
    | true => rw [selectionTyped_more more typed]; rfl
    | false =>
      rw [typed] at h
      cases z with
      | one q =>
        have at_ : wordPos tc s rt q = false := word_none none_
        simp [at_] at h
      | elems => cases h
  · rw [selectionPlaced_root same]
    exact h

theorem slotBase_more (more : Extends rt rt') {z : Sel} {a : StepR Ty}
    (h : slotBase tc s rt z a = true) : slotBase tc s rt' z a = true := by
  rcases more.root z.storage.root with none_ | same
  · cases z with
    | one q =>
      have ty : storageAt tc s rt q = none := storage_none none_
      have at_ : addressTy tc s rt q = none := address_none none_
      cases a <;> first | exact h | (simp [slotBase, StepR.baseTy?, ty, at_] at h) | rfl
    | elems b es =>
      have ty : storageAt tc s rt b.toPlace = none := storage_none none_
      cases a <;> first | exact h | (simp [slotBase, StepR.baseTy?, ty] at h) | rfl
  · rw [slotBase_root same]
    exact h

theorem parentFits_more (more : Extends rt rt') {z : Sel} {a : StepR Ty}
    (h : parentFits tc s rt z a = true) : parentFits tc s rt' z a = true := by
  rcases more.root z.storage.root with none_ | same
  · have base : slotBase tc s rt z a = true → slotBase tc s rt' z a = true := slotBase_more more
    cases z with
    | one q =>
      have ty : storageAt tc s rt q = none := storage_none none_
      have at_ : addressTy tc s rt q = none := address_none none_
      cases a <;> first | exact base h | (simp [parentFits, ty, at_] at h)
    | elems b es =>
      have len : ∀ n, lengthPlace tc s rt (b.toPlace.below [Layout.lengths, n]) = false := fun _ => length_none none_
      cases a <;> first | exact base h | (simp [parentFits, len] at h)
  · rw [parentFits_root same]
    exact h

theorem freshStep_more (more : Extends rt rt') {val : Valuation} {z y : Sel} {a : StepR Ty}
    (h : freshStep tc val s rt z a = some y) : freshStep tc val s rt' z a = some y := by
  unfold freshStep at h ⊢
  split at h
  · rename_i fits
    rw [if_pos (parentFits_more more fits)]
    exact h
  · cases h

theorem freshFold_more (more : Extends rt rt') {val : Valuation} :
    ∀ (ss : List (StepR Ty)) {x : Option Sel} {y : Sel},
      ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) x = some y →
      ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt' z a) x = some y
  | [], _, _, h => h
  | a :: ss, x, y, h => by
    rw [List.foldl_cons] at h ⊢
    cases x with
    | none => rw [Option.bind_none, freshFold_none] at h; cases h
    | some z =>
      rw [Option.bind_some] at h ⊢
      cases step : freshStep tc val s rt z a with
      | none => rw [step, freshFold_none] at h; cases h
      | some w =>
        rw [step] at h
        rw [freshStep_more more step]
        exact freshFold_more more ss h

theorem fresh_more (more : Extends rt rt') {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {y : Sel}
    (h : fresh c val entry now rt act refs p = some y) : fresh c val entry now rt' act refs p = some y := by
  rcases p with ⟨root, steps⟩
  unfold fresh resolvePlaceWith at h ⊢
  cases root with
  | refParam | constant | state => exact freshFold_more more _ h
  | binding r =>
    cases steps with
    | nil => exact h
    | cons a rest =>
      cases a <;> try exact freshFold_more more _ h
      by_cases ref : c.body.isRef r = true
      · simp only [ref, ↓reduceIte] at h ⊢
        exact freshFold_more more _ h
      · simp only [ite_eq_right ref] at h ⊢
        exact freshFold_more more _ h

theorem basesTyped_more (more : Extends rt rt') {val : Valuation} :
    ∀ (ss : List (StepR Ty)) {z : Option Sel}, basesTyped tc val s rt z ss = true →
      basesTyped tc val s rt' z ss = true
  | [], z, _ => by cases z <;> rfl
  | a :: ss, none, h => by cases h
  | a :: ss, some z, h => by
    simp only [basesTyped, Bool.and_eq_true] at h ⊢
    exact ⟨slotBase_more more h.1, basesTyped_more more ss h.2⟩

theorem knownTyped_more (more : Extends rt rt') {val : Valuation} {act : ActId} {l : Loc Ty}
    (h : l.knownTyped tc val s rt act = true) : l.knownTyped tc val s rt' act = true :=
  basesTyped_more more _ h

theorem qualified_more (more : Extends rt rt') {b : Body Ty} {h : Holder Ty} {held : Held}
    (typed : held.qualified tc s rt b h = true) : held.qualified tc s rt' b h = true := by
  unfold Held.qualified at typed ⊢
  split at typed
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at typed ⊢
    exact typed.imp (selectionTyped_more more) fun word => ⟨word.1, selectionPlaced_more more word.2⟩
  · cases typed

theorem typedAt_more (more : Extends rt rt') {want : Ty} {q : Place} (h : typedAt tc s rt want q = true) :
    typedAt tc s rt' want q = true := by
  rcases more.root q.root with none_ | same
  · unfold typedAt at h ⊢
    cases hr : q.root with
    | constant => rfl
    | _ =>
      rw [hr] at none_
      simp [hr, none_] at h
  · rw [typedAt_root same]
    exact h

theorem wordTyped_more (more : Extends rt rt') {want : Ty} {q : Place} (h : wordTyped tc s rt want q = true) :
    wordTyped tc s rt' want q = true := by
  rcases more.root q.root with none_ | same
  · simp [wordTyped, none_] at h
  · rw [wordTyped_types same]
    exact h

end

end Kernel.RowEdit
