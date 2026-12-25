import Whitefoot.OwnProofs.Overlap

/-!
# References that select a descriptor word

A descriptor word is one step below a storage and is no part of a type, so
the frame invariant states where a reference may select one apart from the
typed positions (`RowEdit.wordPos`, `wordTyped`). These are the two readings of
such a place and what each depends on: the type of its root and the value the
root holds.
-/

namespace Kernel

/-- A place covering a child of `p` covers `p` or is that child. -/
theorem cover_one {t p : Place} {a : Nat} (h : t.covers (p.below [a]) = true) :
    t.covers p = true ∨ t = p.below [a] := by
  obtain ⟨hr, r, hl⟩ := ov_covers_iff.mp h
  have hr' : t.root = p.root := hr.symm
  change t.path ++ r = p.path ++ [a] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, a', h1.symm⟩)
  · rcases c' with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, [], by simp [h1]⟩)
    · obtain ⟨hx, _⟩ := List.cons.inj h2
      refine .inr ?_
      obtain ⟨root, path⟩ := t
      simp only at hr' h1
      simp only [Place.below, Place.mk.injEq]
      exact ⟨hr', by rw [h1, ← hx]⟩
    · simp at h2

/-- One step below a place determines the place and the step. -/
theorem below_one_inj {p q : Place} {i j : Nat} (h : p.below [i] = q.below [j]) : p = q ∧ i = j := by
  obtain ⟨r, path⟩ := p
  obtain ⟨r', path'⟩ := q
  simp only [Place.below, Place.mk.injEq] at h
  obtain ⟨rfl, eq⟩ := h
  obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
  exact ⟨rfl, (List.cons.inj last).1⟩

theorem below_two (p : Place) (i j : Nat) : p.below [i, j] = (p.below [i]).below [j] := by
  simp [Place.below]

variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}

private theorem last_step {i : Nat} (h : q.path.getLast? = some i) :
    q = Place.below ⟨q.root, q.path.dropLast⟩ [i] := by
  obtain ⟨r, path⟩ := q
  obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp h
  simp only at eq
  subst eq
  simp only [Place.below, List.dropLast_concat]

/-- A word position is `len`, `cap` or `head` of a storage. -/
theorem wordPos_iff : RowEdit.wordPos tc s rt q = true ↔
    ∃ z i t, q = Place.below z [i] ∧ i < Layout.slots ∧ RowEdit.storageAt tc s rt z = some t ∧
      tc.keyed t = false := by
  constructor
  · intro h
    unfold RowEdit.wordPos at h
    rw [Bool.and_eq_true] at h
    cases last : q.path.getLast? with
    | none => simp [last] at h
    | some i =>
      obtain ⟨lt, base⟩ := h
      simp only [last, Option.any_some, decide_eq_true_eq] at lt
      cases ht : RowEdit.storageAt tc s rt ⟨q.root, q.path.dropLast⟩ with
      | none => simp [ht] at base
      | some t => exact ⟨_, i, t, last_step last, lt, ht, by simpa [ht] using base⟩
  · rintro ⟨⟨r, path⟩, i, t, rfl, lt, base, dense⟩
    simp [RowEdit.wordPos, Place.below, lt, base, dense]

variable [DecidableEq Ty] {want : Ty}

/-- A placed selection of one place is a part of the type or a word. -/
theorem selectionPlaced_one : RowEdit.selectionPlaced tc s rt want (.one q) = true ↔
    RowEdit.addressTy tc s rt q = some want ∨ (want = tc.word ∧ RowEdit.wordPos tc s rt q = true) := by
  simp [RowEdit.selectionPlaced, RowEdit.selectionTyped]

/-- A range selects no word. -/
theorem selectionPlaced_elems {es : List Place} :
    RowEdit.selectionPlaced tc s rt want (.elems q es) = RowEdit.selectionTyped tc s rt want (.elems q es) := by
  simp [RowEdit.selectionPlaced]

theorem placed_of_typed {sel : Sel} (h : RowEdit.selectionTyped tc s rt want sel = true) :
    RowEdit.selectionPlaced tc s rt want sel = true := by
  simp [RowEdit.selectionPlaced, h]

/-- What a formed reference selects is placed. -/
theorem placed_of_source {b : Body Ty} {p : RPlace Ty} {sel : Sel}
    (h : sourcePlaced tc s rt b p want sel = true) : RowEdit.selectionPlaced tc s rt want sel = true := by
  rcases Bool.or_eq_true_iff.mp h with typed | word
  · exact placed_of_typed typed
  · exact (Bool.and_eq_true_iff.mp word).2

/-- What `wordTyped` asks: a word of a storage that is a part of its root. -/
theorem wordTyped_iff : wordTyped tc s rt want q = true ↔
    ∃ z i T t, q = Place.below z [i] ∧ i < Layout.slots ∧ want = tc.word ∧ rt z.root = some T ∧
      typeUnder tc s T ⟨z.root, []⟩ z = some t ∧ (tc.primitive t || tc.handle t) = false ∧
        (tc.elem t).isSome = true ∧ tc.keyed t = false := by
  constructor
  · intro h
    unfold wordTyped at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨word, lt⟩, base⟩ := h
    cases last : q.path.getLast? with
    | none => simp [last] at lt
    | some i =>
      simp only [last, Option.any_some, decide_eq_true_eq] at lt
      cases root : rt q.root with
      | none => simp [root] at base
      | some T =>
        simp only [root, Option.any_some] at base
        cases under : typeUnder tc s T ⟨q.root, []⟩ ⟨q.root, q.path.dropLast⟩ with
        | none => simp [under] at base
        | some t =>
          simp only [under, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at base
          exact ⟨_, i, T, t, last_step last, lt, by simpa using word, root, under, base.1.1, base.1.2, base.2⟩
  · rintro ⟨⟨r, path⟩, i, T, t, rfl, lt, rfl, root, under, plain, elem, dense⟩
    simp only [wordTyped, Place.below, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.any_some, List.dropLast_concat, lt, decide_true, beq_self_eq_true, Bool.and_self,
      Bool.true_and]
    simp only [root, Option.any_some, under, plain, elem, dense, Bool.not_false, Bool.and_self]

/-- The storage of a word is a typed position. -/
theorem wordTyped_storage (h : wordTyped tc s rt want q = true) :
    ∃ z i t, q = Place.below z [i] ∧ i < Layout.slots ∧ want = tc.word ∧ typedAt tc s rt t z = true ∧
      (rt z.root).isSome = true ∧ (tc.primitive t || tc.handle t) = false ∧ (tc.elem t).isSome = true ∧
        tc.keyed t = false := by
  obtain ⟨z, i, T, t, eq, lt, word, root, under, plain, elem, dense⟩ := wordTyped_iff.mp h
  refine ⟨z, i, t, eq, lt, word, ?_, by simp [root], plain, elem, dense⟩
  unfold typedAt
  cases r : z.root <;> simp only <;> rw [r] at root under <;> simp only [root, under, beq_self_eq_true]

/-- A typed storage has its words. -/
theorem wordTyped_of_storage {z : Place} {i : Nat} {t : Ty} (lt : i < Layout.slots)
    (typed : typedAt tc s rt t z = true) (nc : ∀ c, z.root ≠ .constant c)
    (plain : (tc.primitive t || tc.handle t) = false) (elem : (tc.elem t).isSome = true)
    (dense : tc.keyed t = false) : wordTyped tc s rt tc.word (z.below [i]) = true := by
  have here : ∃ T, rt z.root = some T ∧ typeUnder tc s T ⟨z.root, []⟩ z = some t := by
    unfold typedAt at typed
    cases r : z.root with
    | constant c => exact absurd r (nc c)
    | _ =>
      rw [r] at typed
      simp only at typed
      split at typed
      · exact ⟨_, by assumption, by simpa using typed⟩
      · cases typed
  obtain ⟨T, root, under⟩ := here
  exact wordTyped_iff.mpr ⟨z, i, T, t, rfl, lt, rfl, root, under, plain, elem, dense⟩

/-- Where a word lies depends on its root's type and value only. -/
theorem wordTyped_congr (root : rt' q.root = rt q.root) (value : u.get? ⟨q.root, []⟩ = s.get? ⟨q.root, []⟩) :
    wordTyped tc u rt' want q = wordTyped tc s rt want q := by
  simp only [wordTyped, typeUnder, root, value]

/-- A root is no word. -/
theorem wordTyped_root {r : Root} : wordTyped tc s rt want ⟨r, []⟩ = false := by
  simp [wordTyped]

/-- A part of the type of a root, or a descriptor word of one. -/
def placeTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (want : Ty) (q : Place) : Bool :=
  typedAt tc s rt want q || wordTyped tc s rt want q

theorem placeTyped_of_typed (h : typedAt tc s rt want q = true) : placeTyped tc s rt want q = true :=
  Bool.or_eq_true_iff.mpr (.inl h)

theorem placeTyped_of_word (h : wordTyped tc s rt want q = true) : placeTyped tc s rt want q = true :=
  Bool.or_eq_true_iff.mpr (.inr h)

namespace RowEdit

omit [DecidableEq Ty] in
/-- A place a reference may select: a part of a type, or a descriptor word. -/
def Placed (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Prop :=
  (∃ t, addressTy tc s rt q = some t) ∨ wordPos tc s rt q = true

omit [DecidableEq Ty] in
/-- The root of a placed position has a declared type. -/
theorem Placed.rooted (h : Placed tc s rt q) : ∃ T, rt q.root = some T := by
  have root {z : Place} {t : Ty} (ty : addressTy tc s rt z = some t) : ∃ T, rt z.root = some T := by
    obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp ty
    exact ⟨T, eq⟩
  rcases h with ⟨t, ty⟩ | word
  · exact root ty
  · obtain ⟨z, i, t, rfl, _, base, _⟩ := wordPos_iff.mp word
    unfold storageAt at base
    obtain ⟨u, ty, _⟩ := Option.bind_eq_some_iff.mp base
    exact root (z := z) ty

theorem placed_of_selection (h : selectionPlaced tc s rt want (.one q) = true) : Placed tc s rt q := by
  rcases selectionPlaced_one.mp h with ty | ⟨_, word⟩
  · exact .inl ⟨want, ty⟩
  · exact .inr word

end RowEdit

/-! ## What a holder says of the reference it holds -/

variable {b : Body Ty} {h g : Holder Ty} {held : Held}

theorem qualified_iff : held.qualified tc s rt b h = true ↔
    ∃ t z, b.decl? h.name = some (t, .ref) ∧ held.sel? = some z ∧
      (RowEdit.selectionTyped tc s rt t z = true ∨
        (h.targets.any (Loc.mayWord b) = true ∧ RowEdit.selectionPlaced tc s rt t z = true)) := by
  unfold Held.qualified
  cases b.decl? h.name with
  | none => simp
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m <;> cases held.sel? <;> simp

/-- A qualified reference selects a part of its type or a word. -/
theorem qualified_placed (ok : held.qualified tc s rt b h = true) :
    ∃ t z, b.decl? h.name = some (t, .ref) ∧ held.sel? = some z ∧
      RowEdit.selectionPlaced tc s rt t z = true := by
  obtain ⟨t, z, decl, sel, typed | ⟨_, placed⟩⟩ := qualified_iff.mp ok
  · exact ⟨t, z, decl, sel, placed_of_typed typed⟩
  · exact ⟨t, z, decl, sel, placed⟩

/-- A holder with no location that may be a word selects a part of its type. -/
theorem qualified_strict (ok : held.qualified tc s rt b h = true)
    (plain : h.targets.any (Loc.mayWord b) = false) :
    ∃ t z, b.decl? h.name = some (t, .ref) ∧ held.sel? = some z ∧
      RowEdit.selectionTyped tc s rt t z = true := by
  obtain ⟨t, z, decl, sel, typed | ⟨mark, _⟩⟩ := qualified_iff.mp ok
  · exact ⟨t, z, decl, sel, typed⟩
  · rw [plain] at mark
    cases mark

/-- A holder of the same name that keeps the mark of another is qualified
where the other is. -/
theorem qualified_moved (name : g.name = h.name)
    (mark : g.targets.any (Loc.mayWord b) = true → h.targets.any (Loc.mayWord b) = true)
    (ok : held.qualified tc s rt b g = true) : held.qualified tc s rt b h = true := by
  obtain ⟨t, z, decl, sel, typed⟩ := qualified_iff.mp ok
  exact qualified_iff.mpr ⟨t, z, name ▸ decl, sel, typed.imp id (And.imp mark id)⟩

omit [DecidableEq Ty] in
/-- More written steps keep a mark, and a measure among them makes one. -/
theorem mayWord_extend {l : Loc Ty} {steps : List (StepR Ty)} :
    (l.extend steps).mayWord b = (l.mayWord b || steps.any StepR.isMeasure) := by
  cases l with
  | path p =>
    simp only [Loc.extend, Loc.mayWord, Loc.throughMeasure, Loc.known, RPlace.extend, List.any_append]
    cases p.steps.any StepR.isMeasure <;> cases steps.any StepR.isMeasure <;> simp
  | cover a t suf crossed =>
    simp only [Loc.extend, Loc.mayWord, Loc.throughMeasure, Loc.known, List.any_append]
    cases crossed <;> cases a.steps.any StepR.isMeasure <;> cases suf.any StepR.isMeasure <;>
      cases steps.any StepR.isMeasure <;> simp

/-- A selection is placed alike where every position is typed alike. -/
theorem selectionPlaced_congr {sel : Sel} (typed : ∀ z, RowEdit.selectionTyped tc u rt' want z =
      RowEdit.selectionTyped tc s rt want z)
    (word : ∀ q, sel = .one q → RowEdit.wordPos tc u rt' q = RowEdit.wordPos tc s rt q) :
    RowEdit.selectionPlaced tc u rt' want sel = RowEdit.selectionPlaced tc s rt want sel := by
  unfold RowEdit.selectionPlaced
  rw [typed]
  cases sel with
  | one q => simp only [word q rfl]
  | elems => rfl

variable {act : ActId} {n : String}

/-- A binding that holds a word holds a reference to it. -/
theorem bindingWord_iff : bindingWord tc s rt act want n = true ↔
    ∃ p ks, s.root? (.binding act n) = some (.ref p ks) ∧ wordTyped tc s rt want p = true := by
  unfold bindingWord
  cases h : s.root? (.binding act n) with
  | none => simp
  | some v => cases v <;> simp

theorem bindingWord_congr (held : u.root? (.binding act n) = s.root? (.binding act n))
    (same : ∀ p ks, s.root? (.binding act n) = some (.ref p ks) →
      rt' p.root = rt p.root ∧ u.get? ⟨p.root, []⟩ = s.get? ⟨p.root, []⟩) :
    bindingWord tc u rt' act want n = bindingWord tc s rt act want n := by
  unfold bindingWord
  rw [held]
  cases h : s.root? (.binding act n) with
  | none => rfl
  | some v =>
    cases v with
    | ref p ks => exact wordTyped_congr (same p ks h).1 (same p ks h).2
    | owned => rfl
    | range => rfl

/-- Two bindings that hold one reference hold the same word. -/
theorem bindingWord_moved {m : String} {v : Held} (before : s.root? (.binding act n) = some v)
    (after : u.root? (.binding act m) = some v)
    (same : ∀ p ks, v = .ref p ks → rt' p.root = rt p.root ∧ u.get? ⟨p.root, []⟩ = s.get? ⟨p.root, []⟩) :
    bindingWord tc u rt' act want m = bindingWord tc s rt act want n := by
  unfold bindingWord
  rw [before, after]
  cases v with
  | ref p ks => exact wordTyped_congr (same p ks rfl).1 (same p ks rfl).2
  | owned => rfl
  | range => rfl

/-- A holder that keeps the name of another and its mark is typed where the
other is. -/
theorem holderTyped_moved {b : Body Ty} {x y : Holder Ty} (name : y.name = x.name)
    (mark : y.targets.any (Loc.mayWord b) = true → x.targets.any (Loc.mayWord b) = true)
    (typed : holderTyped tc s rt b act y = true) : holderTyped tc s rt b act x = true := by
  unfold holderTyped at typed ⊢
  rw [name] at typed
  cases decl : b.decl? x.name with
  | none => rfl
  | some d =>
    obtain ⟨t, mode⟩ := d
    cases mode with
    | own => rfl
    | ref =>
      simp only [decl] at typed
      rcases Bool.or_eq_true_iff.mp typed with part | word
      · exact Bool.or_eq_true_iff.mpr (.inl part)
      · obtain ⟨m, held⟩ := Bool.and_eq_true_iff.mp word
        exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨mark m, held⟩))

end Kernel
