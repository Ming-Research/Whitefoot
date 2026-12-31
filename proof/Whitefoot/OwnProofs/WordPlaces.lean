module

public import Whitefoot.OwnProofs.Overlap

/-!
# References that select a descriptor word

A descriptor word lies below a storage or a key set (`wordPath`) and is no
part of a type, so the frame invariant states where a reference may select one apart from the
typed positions (`RowEdit.wordPos`, `wordTyped`). These are the two readings of
such a place and what each depends on: the type of its root and the value the
root holds.
-/

@[expose] public section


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

/-- The types and steps that have descriptor words. -/
theorem wordPath_shape {t : Ty} {ws : Path} (word : wordPath tc t ws = true) :
    (tc.primitive t || tc.handle t) = false ∧ ((∃ i, ws = [i] ∧
      (((∃ e, tc.elem t = some e ∧ tc.keyed t = false) ∧ i < Layout.slots) ∨
        (tc.elem t = none ∧ tc.keySet t = true ∧ tc.fields t = [] ∧ tc.variants t = [] ∧ i < 2))) ∨
      ∃ n e, ws = [Layout.lengths, n] ∧ tc.elem t = some e ∧ tc.keyed t = true ∧ n < 2 ^ 64) := by
  rcases ws with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · cases word
  · simp only [wordPath, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists,
      Option.isNone_iff_eq_none, List.isEmpty_iff, decide_eq_true_eq] at word
    obtain ⟨plain, ⟨⟨dense, e, el⟩, lt⟩ | ⟨⟨⟨⟨el, keys⟩, fields⟩, variants⟩, lt⟩⟩ := word
    · exact ⟨plain, .inl ⟨i, rfl, .inl ⟨⟨e, el, dense⟩, lt⟩⟩⟩
    · exact ⟨plain, .inl ⟨i, rfl, .inr ⟨el, keys, fields, variants, lt⟩⟩⟩
  · simp only [wordPath, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists, beq_iff_eq,
      decide_eq_true_eq] at word
    obtain ⟨⟨⟨⟨plain, e, el⟩, keyed⟩, rfl⟩, bound⟩ := word
    exact ⟨plain, .inr ⟨j, e, rfl, el, keyed, bound⟩⟩
  · cases word

/-- A map has a number for each length a selection of its entries may have. -/
theorem wordPath_length {t e : Ty} {n : Nat} (plain : (tc.primitive t || tc.handle t) = false)
    (el : tc.elem t = some e) (keyed : tc.keyed t = true) (bound : n < 2 ^ 64) :
    wordPath tc t [Layout.lengths, n] = true := by
  simp only [wordPath, plain, el, keyed, Option.isSome_some, beq_self_eq_true, Bool.not_false, Bool.and_self,
    decide_eq_true bound]

/-- A word has a step of its own. -/
theorem wordPath_ne {t : Ty} {ws : Path} (word : wordPath tc t ws = true) : ws ≠ [] := by
  rintro rfl
  cases word

/-- The first step to a word leads to no part of a type, neither by the
address nor by the value. -/
theorem wordPath_head {t : Ty} {ws : Path} (word : wordPath tc t ws = true) : ∃ i rest, ws = i :: rest ∧
    (∀ s q l, RowEdit.route tc s q t (i :: l) = none) ∧ ∀ v l, typeAtPath tc t v (i :: l) = none := by
  obtain ⟨plain, ⟨i, rfl, ⟨⟨e, el, _⟩, lt⟩ | ⟨el, _, fields, variants, _⟩⟩ | ⟨n, e, rfl, el, _⟩⟩ := wordPath_shape word
  · have ne : (i == Layout.slots) = false := by simpa using Nat.ne_of_lt lt
    refine ⟨i, [], rfl, fun s q l => ?_, fun v l => ?_⟩
    · cases l <;> simp [RowEdit.route, el, ne]
    · cases l <;> simp [typeAtPath, el, ne]
  · have none : ∀ v, partTy tc t v i = none := by
      intro v
      cases v <;> simp [partTy, fields, variants]
    refine ⟨i, [], rfl, fun s q l => ?_, fun v l => ?_⟩
    · simp only [RowEdit.route, plain, el, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [none, Option.bind_none]
      · rfl
    · cases l <;> simp [typeAtPath, el, none]
  · have ne : (Layout.lengths == Layout.slots) = false := rfl
    refine ⟨Layout.lengths, [n], rfl, fun s q l => ?_, fun v l => ?_⟩
    · cases l <;> simp [RowEdit.route, el, ne]
    · cases l <;> simp [typeAtPath, el, ne]

/-- No word lies on the way to another of the same value. -/
theorem wordPath_prefix {t : Ty} {l ws : Path} (short : wordPath tc t l = true) (long : wordPath tc t ws = true)
    (pre : l <+: ws) : l = ws := by
  have clash : ∀ i, i < Layout.lengths → Layout.lengths = i → False := fun _ lt eq => Nat.ne_of_lt lt eq.symm
  obtain ⟨_, ⟨i, rfl, how⟩ | ⟨n, _, rfl, _⟩⟩ := wordPath_shape short <;>
    obtain ⟨_, ⟨j, rfl, _⟩ | ⟨m, _, rfl, _⟩⟩ := wordPath_shape long
  · exact pre.eq_of_length rfl
  · have eq : Layout.lengths = i := (List.cons_prefix_cons.mp pre).1.symm
    refine (clash i ?_ eq).elim
    rcases how with ⟨_, lt⟩ | ⟨_, _, _, _, lt⟩
    · exact Nat.lt_trans lt (by decide)
    · exact Nat.lt_trans lt (by decide)
  · exact absurd pre.length_le (by simp)
  · exact pre.eq_of_length rfl

/-- A place cut at a step of its path. -/
theorem place_cut (q : Place) (n : Nat) : q = Place.below ⟨q.root, q.path.take n⟩ (q.path.drop n) := by
  simp [Place.below]

/-- A word position is a descriptor word of an addressed place. -/
theorem wordPos_iff : RowEdit.wordPos tc s rt q = true ↔
    ∃ z ws t, q = Place.below z ws ∧ wordPath tc t ws = true ∧ RowEdit.addressTy tc s rt z = some t := by
  constructor
  · intro h
    obtain ⟨n, _, h⟩ := List.any_eq_true.mp h
    cases ty : RowEdit.addressTy tc s rt ⟨q.root, q.path.take n⟩ with
    | none => simp [ty] at h
    | some t => exact ⟨_, _, t, place_cut q n, by simpa [ty] using h, ty⟩
  · rintro ⟨⟨r, path⟩, ws, t, rfl, word, base⟩
    refine List.any_eq_true.mpr ⟨path.length, ?_, ?_⟩
    · have := List.length_pos_iff.mpr (wordPath_ne word)
      simp only [Place.below, List.mem_range, List.length_append]
      omega
    · simp only [Place.below, List.take_left' rfl, List.drop_left' rfl, base, Option.any_some, word]

/-- Whether a place is a word depends on what the places of its root have as
types. -/
theorem wordPos_congr (same : ∀ z : Place, z.root = q.root →
    RowEdit.addressTy tc u rt' z = RowEdit.addressTy tc s rt z) :
    RowEdit.wordPos tc u rt' q = RowEdit.wordPos tc s rt q := by
  unfold RowEdit.wordPos
  congr 1
  funext n
  rw [same ⟨q.root, q.path.take n⟩ rfl]

variable [DecidableEq Ty] {want : Ty}

/-- A checked measure step leads to a word of an addressed place or to the
boundaries of a run of segments. -/
theorem measure_word {i : Nat} (fits : RowEdit.parentFits tc s rt (.one q) (.measure i) = true) :
    ∃ t, RowEdit.addressTy tc s rt q = some t ∧
      (wordPath tc t [i] = true ∨ (RowEdit.storageAt tc s rt q = some t ∧ tc.boundsPart t i = true)) := by
  simp only [RowEdit.parentFits] at fits
  rcases Bool.or_eq_true_iff.mp fits with word | bounds
  · obtain ⟨t, ty, path⟩ := any_witness word
    exact ⟨t, ty, .inl path⟩
  · obtain ⟨t, base, part⟩ := any_witness bounds
    have ty : RowEdit.addressTy tc s rt q = some t := by
      unfold RowEdit.storageAt at base
      obtain ⟨u, ty, same⟩ := Option.bind_eq_some_iff.mp base
      split at same
      · cases same
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp same
        exact ty
    exact ⟨t, ty, .inr ⟨base, part⟩⟩

omit [DecidableEq Ty] in
/-- A number that a `u64` holds is a value of the word's type. -/
theorem number_fits (law : LawfulCells tc) {n : Nat} (bound : n < 2 ^ 64) (holes : List Path) :
    fitsF tc 1 tc.word (.int 64 false n) holes = true := by
  have scalar : tc.scalar tc.word (.int 64 false n) = true := by
    rw [law.word_scalar]
    refine Owned.isInt_iff.mpr ⟨n, rfl, ?_⟩
    simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega
  simp [fitsF, law.word_primitive, scalar]

omit [DecidableEq Ty] in
/-- A place that holds a length of selected entries is a word of the map they
are in, and holds the number of them, a `u64`. -/
theorem lengthPlace_iff : RowEdit.lengthPlace tc s rt q = true ↔
    ∃ b n t, q = Place.below b [Layout.lengths, n] ∧ RowEdit.storageAt tc s rt b = some t ∧
      (tc.keyed t = true ∧ n < 2 ^ 64) ∧ s.get? q = some (.owned (.int 64 false n)) := by
  obtain ⟨root, path⟩ := q
  constructor
  · intro h
    unfold RowEdit.lengthPlace at h
    split at h
    · rename_i n i above cut
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, base⟩, bound⟩, value⟩ := h
      cases storage : RowEdit.storageAt tc s rt ⟨root, above.reverse⟩ with
      | none => simp [storage] at base
      | some t =>
        refine ⟨⟨root, above.reverse⟩, n, t, ?_, storage, ⟨by simpa [storage] using base, bound⟩, value⟩
        have whole := congrArg List.reverse cut
        simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at whole
        simp [Place.below, whole]
    · cases h
  · rintro ⟨⟨r, above⟩, n, t, eq, storage, ⟨keyed, bound⟩, value⟩
    simp only [Place.below, Place.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [RowEdit.lengthPlace, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.reverse_reverse, beq_self_eq_true, storage, Option.any_some, keyed,
      decide_eq_true bound, value, Bool.and_self]

omit [DecidableEq Ty] in
theorem lengthPlace_word (h : RowEdit.lengthPlace tc s rt q = true) : RowEdit.wordPos tc s rt q = true := by
  obtain ⟨b, n, t, rfl, storage, ⟨keyed, bound⟩, _⟩ := lengthPlace_iff.mp h
  unfold RowEdit.storageAt at storage
  obtain ⟨u, address, typed⟩ := Option.bind_eq_some_iff.mp storage
  split at typed
  · cases typed
  rename_i plain
  obtain ⟨e, el, rfl⟩ := Option.map_eq_some_iff.mp typed
  exact wordPos_iff.mpr ⟨b, _, u, rfl, wordPath_length (by simpa using plain) el keyed bound, address⟩

omit [DecidableEq Ty] in
/-- The length of selected entries is in the storage of the map they are in. -/
theorem length_base {b : Place} {n : Nat} (h : RowEdit.lengthPlace tc s rt (b.below [Layout.lengths, n]) = true) :
    (RowEdit.storageAt tc s rt b).any tc.keyed = true := by
  obtain ⟨z, m, t, eq, storage, ⟨keyed, _⟩, _⟩ := lengthPlace_iff.mp h
  rw [below_two, below_two] at eq
  rw [(below_one_inj (below_one_inj eq).1).1, storage]
  exact keyed

/-- A checked measure step on selected elements is at a place that holds their
number. -/
theorem measure_length {b : RunBase} {es : List Place} {i : Nat}
    (fits : RowEdit.parentFits tc s rt (.elems b es) (.measure i) = true) :
    RowEdit.lengthPlace tc s rt (b.below [Layout.lengths, es.length]) = true := fits

/-- A placed selection of one place is a part of the type or a word. -/
theorem selectionPlaced_one : RowEdit.selectionPlaced tc s rt want (.one q) = true ↔
    RowEdit.addressTy tc s rt q = some want ∨ (want = tc.word ∧ RowEdit.wordPos tc s rt q = true) := by
  simp [RowEdit.selectionPlaced, RowEdit.selectionTyped]

/-- A range selects no word. -/
theorem selectionPlaced_elems {b : RunBase} {es : List Place} :
    RowEdit.selectionPlaced tc s rt want (.elems b es) = RowEdit.selectionTyped tc s rt want (.elems b es) := by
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

/-- What `wordTyped` asks: a word of a part of its root. -/
theorem wordTyped_iff : wordTyped tc s rt want q = true ↔
    ∃ z ws T t, q = Place.below z ws ∧ wordPath tc t ws = true ∧ want = tc.word ∧ rt z.root = some T ∧
      typeUnder tc s T ⟨z.root, []⟩ z = some t := by
  constructor
  · intro h
    unfold wordTyped at h
    obtain ⟨word, h⟩ := Bool.and_eq_true_iff.mp h
    cases root : rt q.root with
    | none => simp [root] at h
    | some T =>
      rw [root, Option.any_some] at h
      obtain ⟨n, _, h⟩ := List.any_eq_true.mp h
      cases under : typeUnder tc s T ⟨q.root, []⟩ ⟨q.root, q.path.take n⟩ with
      | none => simp [under] at h
      | some t =>
        exact ⟨_, _, T, t, place_cut q n, by simpa [under] using h, by simpa using word, root, under⟩
  · rintro ⟨⟨r, path⟩, ws, T, t, rfl, word, rfl, root, under⟩
    simp only at root under
    simp only [wordTyped, beq_self_eq_true, Bool.true_and, Place.below, root, Option.any_some]
    refine List.any_eq_true.mpr ⟨path.length, ?_, ?_⟩
    · have := List.length_pos_iff.mpr (wordPath_ne word)
      simp only [List.mem_range, List.length_append]
      omega
    · simp only [List.take_left' rfl, List.drop_left' rfl, under, Option.any_some, word]

/-- What a word belongs to is a typed position. -/
theorem wordTyped_storage (h : wordTyped tc s rt want q = true) :
    ∃ z ws t, q = Place.below z ws ∧ wordPath tc t ws = true ∧ want = tc.word ∧ typedAt tc s rt t z = true ∧
      (rt z.root).isSome = true := by
  obtain ⟨z, ws, T, t, eq, word, ty, root, under⟩ := wordTyped_iff.mp h
  refine ⟨z, ws, t, eq, word, ty, ?_, by simp [root]⟩
  unfold typedAt
  cases r : z.root <;> simp only <;> rw [r] at root under <;> simp only [root, under, beq_self_eq_true]

/-- A word is of the word type. -/
theorem wordTyped_ty (h : wordTyped tc s rt want q = true) : want = tc.word := by
  obtain ⟨_, _, _, _, _, _, eq, _⟩ := wordTyped_iff.mp h
  exact eq

/-- A typed position has its words. -/
theorem wordTyped_of_storage {z : Place} {ws : Path} {t : Ty} (word : wordPath tc t ws = true)
    (typed : typedAt tc s rt t z = true) (nc : ∀ c, z.root ≠ .constant c) :
    wordTyped tc s rt tc.word (z.below ws) = true := by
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
  exact wordTyped_iff.mpr ⟨z, ws, T, t, rfl, word, rfl, root, under⟩

/-- Where a word lies depends on its root's type and value only. -/
theorem wordTyped_congr (root : rt' q.root = rt q.root) (value : u.get? ⟨q.root, []⟩ = s.get? ⟨q.root, []⟩) :
    wordTyped tc u rt' want q = wordTyped tc s rt want q := by
  simp only [wordTyped, typeUnder, root, value]

/-- A root is no word. -/
theorem wordTyped_root {r : Root} : wordTyped tc s rt want ⟨r, []⟩ = false := by
  cases root : rt r <;> simp [wordTyped, root]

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
  · obtain ⟨z, _, t, rfl, _, base⟩ := wordPos_iff.mp word
    exact root (z := z) base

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
