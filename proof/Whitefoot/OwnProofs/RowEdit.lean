module

public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.Sparse
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# Replay of a bounded walk at one edit

An edit preserves the descriptors used by a resolved walk when it protects
the holder and the ancestors of its selection. Both the known path and the
mapped suffix use the same prefix argument. A range retains its base even
when it has no elements, and an edit within a segment's slots preserves its
extent.
-/

@[expose] public section


namespace Kernel.RowEdit

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {s u : Store}

/-- Walking an address depends only on the contents of its root.
Binding a reference or removing a newer activation leaves every walk
in an unchanged root intact. -/
theorem route_eq (q : Place) (t : Ty) (ps : Path)
    (same : ∀ p : Place, p.root = q.root → u.get? p = s.get? p) :
    route tc u q t ps = route tc s q t ps := by
  cases ps with
  | nil => rfl
  | cons i rest =>
    simp only [RowEdit.route, same q rfl]
    split
    · rfl
    · split
      · split <;> try rfl
        rename_i v _
        cases h : partTy tc t v i with
        | none => rfl
        | some child =>
          exact route_eq (q.below [i]) child rest (fun p hp => same p hp)
      · cases rest with
        | nil => rfl
        | cons j tail =>
          by_cases hi : (i == Layout.slots) = true
          · simp only [hi, ite_true]
            exact route_eq (q.below [i, j]) _ tail (fun p hp => same p hp)
          · simp [hi]
termination_by ps.length

/-- A successfully typed prefix can be factored out of any longer route,
including a route that fails after that prefix. -/
theorem route_append {p : Path} {q : Place} {t a : Ty}
    (short : route tc s q t p = some a) (tail : Path) :
    route tc s q t (p ++ tail) = route tc s (q.below p) a tail := by
  cases p with
  | nil =>
    simp [route] at short
    subst a
    simp [Place.below]
  | cons i rest =>
    rw [List.cons_append, route]
    rw [route] at short
    split at short
    · contradiction
    · rename_i outer
      rw [ite_eq_right outer]
      cases el : tc.elem t with
      | none =>
        simp only [el] at short
        split at short
        · rename_i v _
          cases f : partTy tc t v i with
          | none => simp [f] at short
          | some child =>
            simp only [f, Option.bind_some] at short ⊢
            simpa [Place.below] using route_append short tail
        · contradiction
      | some child =>
        cases rest with
        | nil => simp [el] at short
        | cons j rest =>
          by_cases hi : i == Layout.slots
          · simp only [el, List.cons_append, hi, ite_true] at short ⊢
            simpa [Place.below] using route_append short tail
          · simp [el, hi] at short
termination_by p.length

/-- A prefix attested in the same store fixes the type from which
the rest of the address has to continue. -/
theorem route_cut {p tail : Path} {q : Place} {t a b : Ty}
    (short : route tc s q t p = some a) (long : route tc s q t (p ++ tail) = some b) :
    route tc s (q.below p) a tail = some b := by
  rw [route_append short] at long
  exact long

/-- The declarations that permit a storage projection. -/
theorem storage_facts {rt : Root → Option Ty} {b : Place} {t : Ty}
    (base : storageAt tc s rt b = some t) :
    addressTy tc s rt b = some t ∧ (tc.primitive t || tc.handle t) = false ∧
      ∃ e, tc.elem t = some e := by
  unfold storageAt at base
  cases h : addressTy tc s rt b with
  | none => simp [h] at base
  | some a =>
    simp [h] at base
    obtain ⟨⟨hp, hh⟩, el, rfl⟩ := base
    exact ⟨rfl, by simp [hp, hh], el⟩

/-- A range's base supplies the type of every one of its slots. The
argument uses no occupancy or bound on a slot. -/
theorem slot_types {rt : Root → Option Ty} {b : Place} {es : List Place} {t e : Ty}
    (base : storageAt tc s rt b = some t) (el : tc.elem t = some e) (slots : SlotsOf b es) :
    ∀ p ∈ es, addressTy tc s rt p = some e := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨h, outer, _⟩ := storage_facts base
  unfold addressTy at h ⊢
  cases hr : rt b.root with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.bind_some] at h
    simp only [Place.below, hr, Option.bind_some, route_append h, route, outer, el, beq_self_eq_true,
      ite_true, Bool.false_eq_true, ite_false]

/-- No part of a type lies on the way from a value to one of its descriptor
words, at the word or below it. -/
theorem word_route {rt : Root → Option Ty} {z : Place} {t : Ty} {l ws : Path} (word : wordPath tc t ws = true)
    (base : addressTy tc s rt z = some t) (pre : l <+: ws) (ne : l ≠ []) (m : Path) :
    addressTy tc s rt (z.below (l ++ m)) = none := by
  obtain ⟨i, rest, rfl, no, _⟩ := wordPath_head word
  obtain ⟨j, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp pre
  unfold addressTy at base ⊢
  cases hT : rt z.root with
  | none => simp [hT] at base
  | some T =>
    simp only [hT, Option.bind_some] at base
    show (rt z.root).bind (fun T => route tc s ⟨z.root, []⟩ T (z.path ++ (j :: l ++ m))) = none
    rw [hT, Option.bind_some, route_append base, List.cons_append, no]

/-- A descriptor word of an addressed place has no address type. -/
theorem word_untyped {rt : Root → Option Ty} {z : Place} {t : Ty} {ws : Path} (word : wordPath tc t ws = true)
    (base : addressTy tc s rt z = some t) : addressTy tc s rt (z.below ws) = none := by
  have none := word_route word base (List.prefix_refl ws) (wordPath_ne word) []
  rwa [List.append_nil] at none

/-- A descriptor word is no part of a type. -/
theorem wordPos_untyped {rt : Root → Option Ty} {q : Place} (word : wordPos tc s rt q = true) :
    addressTy tc s rt q = none := by
  obtain ⟨z, ws, t, rfl, path, base⟩ := wordPos_iff.mp word
  exact word_untyped path base

/-- The boundaries of a run of segments are part 4 of its storage. -/
theorem bounds_index {t : Ty} {i : Nat} (part : tc.boundsPart t i = true) : i = Layout.bounds := by
  simp only [TypeCells.boundsPart, Bool.and_eq_true, beq_iff_eq] at part
  exact part.2

/-- A part of a storage has no address type. -/
theorem part_untyped {rt : Root → Option Ty} {q : Place} {t : Ty} (i : Nat) (base : storageAt tc s rt q = some t) :
    addressTy tc s rt (q.below [i]) = none := by
  obtain ⟨ta, np, e, el⟩ := storage_facts base
  unfold addressTy at ta ⊢
  cases hT : rt q.root with
  | none => simp [hT] at ta
  | some T =>
    simp only [hT, Option.bind_some] at ta
    show (rt q.root).bind (fun T => route tc s ⟨q.root, []⟩ T (q.path ++ [i])) = none
    simp only [hT, Option.bind_some]
    rw [route_append ta]
    simp [route, el]

/-- The boundaries of a run of segments have no address type. -/
theorem bounds_untyped {rt : Root → Option Ty} {q : Place} {t : Ty} {i : Nat} (base : storageAt tc s rt q = some t)
    (_ : tc.boundsPart t i = true) : addressTy tc s rt (q.below [i]) = none :=
  part_untyped i base

/-- A part of a storage that is no word of its own, its slots among them, is no
descriptor word. -/
theorem part_no_word {rt : Root → Option Ty} {q : Place} {t : Ty} {i : Nat} (base : storageAt tc s rt q = some t)
    (past : Layout.slots ≤ i) : wordPos tc s rt (q.below [i]) = false := by
  obtain ⟨ta, _, e, el⟩ := storage_facts base
  refine Bool.eq_false_iff.mpr fun word => ?_
  obtain ⟨z, ws, u, eq, path, tu⟩ := wordPos_iff.mp word
  obtain ⟨plain, ⟨j, rfl, how⟩ | ⟨n, e', rfl, el', keyed, bound⟩⟩ := wordPath_shape path
  · obtain ⟨rfl, rfl⟩ := below_one_inj eq
    obtain rfl := Option.some.inj (ta.symm.trans tu)
    rcases how with ⟨_, lt⟩ | ⟨no, _⟩
    · exact absurd lt (Nat.not_lt.mpr past)
    · rw [el] at no
      cases no
  · rw [below_two] at eq
    obtain ⟨rfl, _⟩ := below_one_inj eq
    have none := word_route (wordPath_length (n := n) plain el' keyed bound) tu (l := [Layout.lengths])
      ⟨[n], rfl⟩ (by simp) []
    rw [List.append_nil, ta] at none
    cases none

/-- The boundaries of a run of segments are no descriptor word. -/
theorem bounds_no_word {rt : Root → Option Ty} {q : Place} {t : Ty} {i : Nat} (base : storageAt tc s rt q = some t)
    (part : tc.boundsPart t i = true) : wordPos tc s rt (q.below [i]) = false :=
  part_no_word base (by rw [bounds_index part]; decide)

/-- What a checked measure step leads to has no address type. -/
theorem measure_untyped [DecidableEq Ty] {rt : Root → Option Ty} {q : Place} {i : Nat}
    (fits : parentFits tc s rt (.one q) (.measure i) = true) : addressTy tc s rt (q.below [i]) = none := by
  obtain ⟨t, base, path | ⟨storage, part⟩⟩ := measure_word fits
  · exact word_untyped path base
  · exact bounds_untyped storage part

/-- A part of a type is no descriptor word. -/
theorem wordPos_typed {rt : Root → Option Ty} {q : Place} {t : Ty} (ty : addressTy tc s rt q = some t) :
    wordPos tc s rt q = false := by
  refine Bool.eq_false_iff.mpr fun word => ?_
  rw [wordPos_untyped word] at ty
  cases ty

private theorem below_cut {z z' : Place} {l ws : Path} (eq : z.below l = z'.below ws) :
    (∃ c, z' = z.below c ∧ l = c ++ ws) ∨ ∃ c, z = z'.below c ∧ ws = c ++ l := by
  obtain ⟨r, p⟩ := z
  obtain ⟨r', p'⟩ := z'
  simp only [Place.below, Place.mk.injEq] at eq
  obtain ⟨rfl, path⟩ := eq
  rcases List.append_eq_append_iff.mp path with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · exact .inl ⟨c, by simp [Place.below, h1], h2⟩
  · exact .inr ⟨c, by simp [Place.below, h1], h2⟩

/-- A place on the way from an addressed place to one of its words, which is
itself a word of an addressed place, is that word of that place. -/
theorem word_unique {rt : Root → Option Ty} {z z' : Place} {t t' : Ty} {l ws ws' : Path}
    (word : wordPath tc t ws = true) (base : addressTy tc s rt z = some t)
    (word' : wordPath tc t' ws' = true) (base' : addressTy tc s rt z' = some t')
    (pre : l <+: ws) (ne : l ≠ []) (eq : z.below l = z'.below ws') : z = z' ∧ l = ws ∧ ws' = ws := by
  have same : z' = z ∧ l = ws' := by
    rcases below_cut eq with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · by_cases empty : c = []
      · subst empty
        exact ⟨by simp [Place.below], rfl⟩
      · have none := word_route word base ((List.prefix_append c ws').trans pre) empty []
        rw [List.append_nil, base'] at none
        cases none
    · by_cases empty : c = []
      · subst empty
        exact ⟨by simp [Place.below], rfl⟩
      · have none := word_route word' base' (List.prefix_append c l) empty []
        rw [List.append_nil, base] at none
        cases none
  obtain ⟨rfl, rfl⟩ := same
  obtain rfl := Option.some.inj (base.symm.trans base')
  have whole := wordPath_prefix word' word pre
  exact ⟨rfl, whole, whole⟩

/-- A place a reference may select that covers a word covers the place the
word belongs to, or is the word. -/
theorem word_over {rt : Root → Option Ty} {a z : Place} {t : Ty} {ws : Path} (word : wordPath tc t ws = true)
    (base : addressTy tc s rt z = some t) (placed : Placed tc s rt a) (cover : a.covers (z.below ws) = true) :
    a.covers z = true ∨ a = z.below ws := by
  obtain ⟨root, m, path⟩ := ov_covers_iff.mp cover
  have eq : a.below m = z.below ws := by
    obtain ⟨r, p⟩ := a
    simp only [Place.below] at root path ⊢
    rw [path, root]
  rcases below_cut eq with ⟨c, rfl, _⟩ | ⟨l, rfl, rfl⟩
  · exact .inl (ov_covers_below a c)
  by_cases empty : l = []
  · subst empty
    exact .inl (by simp [Place.below, ov_covers_refl])
  have pre := List.prefix_append l m
  rcases placed with ⟨u, ty⟩ | isWord
  · have none := word_route word base pre empty []
    rw [List.append_nil, ty] at none
    cases none
  · obtain ⟨z', ws', t', same, word', base'⟩ := wordPos_iff.mp isWord
    obtain ⟨_, eq, _⟩ := word_unique word base word' base' pre empty same
    exact .inr (by rw [← eq])

/-- A field of a value has an address of its type. -/
theorem field_typed {rt : Root → Option Ty} {q : Place} {t : Ty} {v : Owned} {i : Nat}
    (ty : addressTy tc s rt q = some t) (value : s.get? q = some (.owned v))
    (plain : (tc.primitive t || tc.handle t) = false) (el : tc.elem t = none)
    (part : (partTy tc t v i).isSome = true) : ∃ u, addressTy tc s rt (q.below [i]) = some u := by
  obtain ⟨u, part⟩ := Option.isSome_iff_exists.mp part
  refine ⟨u, ?_⟩
  unfold addressTy at ty ⊢
  cases hT : rt q.root with
  | none => simp [hT] at ty
  | some T =>
    simp only [hT, Option.bind_some] at ty
    show (rt q.root).bind (fun T => route tc s ⟨q.root, []⟩ T (q.path ++ [i])) = some u
    have self : (⟨q.root, []⟩ : Place).below q.path = q := by cases q; simp [Place.below]
    rw [hT, Option.bind_some, route_append ty, self]
    simp [route, plain, el, value, part]

/-- The one base lookup of the range check suffices to type all the
ordered elements. The declaration must accept a range even for an
empty list, when element membership says nothing. -/
theorem range_types [DecidableEq Ty] {rt : Root → Option Ty} {b : RunBase} {es : List Place} {want : Ty}
    (h : selectionTyped tc s rt want (.elems b es) = true) :
    ∃ t e, storageAt tc s rt b = some t ∧ tc.elem t = some e ∧ tc.rangeElem? want = some e ∧
      es.Nodup ∧ ∀ p ∈ es, addressTy tc s rt p = some e := by
  cases hb : storageAt tc s rt b with
  | none => simp [selectionTyped, hb] at h
  | some t =>
    simp only [selectionTyped, hb, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨slots, unique⟩ := ov_range_ok h.2
    obtain ⟨_, _, e, he⟩ := storage_facts hb
    exact ⟨t, e, rfl, he, h.1.1.symm.trans he, unique, slot_types hb he slots⟩

/-- A written step that selects one descriptor word is a measure. Every other
step ends at a field or at a slot. -/
theorem word_step [DecidableEq Ty] {rt : Root → Option Ty} {z : Sel} {a : StepR Ty} {q : Place}
    (slots : SibsO (some z)) (step : freshStep tc val s rt z a = some (.one q))
    (word : wordPos tc s rt q = true) : ∃ i, a = .measure i := by
  unfold freshStep at step
  split at step
  case isFalse => cases step
  rename_i parent
  unfold formationStep at step
  split at step
  case isFalse => cases step
  have clash {p : Place} {k : Nat} {t : Ty} (base : storageAt tc s rt p = some t)
      (eq : q = p.below [Layout.slots, k]) : False := by
    obtain ⟨_, _, e, el⟩ := storage_facts base
    have ty := slot_types base el (es := [q]) (fun x mem => ⟨k, (List.mem_singleton.mp mem).trans eq⟩) q
      List.mem_cons_self
    rw [wordPos_untyped word] at ty
    cases ty
  have field {p : Place} {t : Ty} {v : Owned} {i : Nat} (ty : addressTy tc s rt p = some t)
      (value : s.get? p = some (.owned v)) (plain : (!(tc.primitive t || tc.handle t)) = true)
      (el : tc.elem t = none) (typed : fieldStepTyped tc t a = true) (same : partTy tc t v i = stepTy tc t a)
      (eq : p.below [i] = q) : False := by
    simp only [fieldStepTyped, Bool.and_eq_true] at typed
    obtain ⟨u, there⟩ := field_typed ty value (by simpa using plain) el (by rw [same]; exact typed.1.2)
    rw [eq, wordPos_untyped word] at there
    cases there
  cases z with
  | one p =>
    cases a with
    | measure i => exact ⟨i, rfl⟩
    | deref => simp [parentFits] at parent
    | field i =>
      obtain rfl : p.below [i] = q := by simpa [selStep] using step
      simp only [parentFits] at parent
      split at parent
      case h_2 => cases parent
      rename_i t v ty value
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at parent
      obtain ⟨⟨⟨⟨plain, el⟩, typed⟩, same⟩, _⟩ := parent
      exact (field ty value plain el typed same rfl).elim
    | payload k i =>
      obtain rfl : p.below [i] = q := by simpa [selStep] using step
      simp only [parentFits] at parent
      split at parent
      case h_2 => cases parent
      rename_i t v ty value
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at parent
      obtain ⟨⟨⟨⟨plain, el⟩, typed⟩, same⟩, _⟩ := parent
      exact (field ty value plain el typed same rfl).elim
    | index t i =>
      have base : storageAt tc s rt p = some t := by simpa [parentFits, slotBase, StepR.baseTy?] using parent
      simp only [selStep] at step
      obtain ⟨⟨_, h, c⟩, _, inner⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨y, first, eq⟩ := Option.map_eq_some_iff.mp inner
      obtain ⟨k, at'⟩ := ov_slotsOf_slotPlaces _ _ _ _ _ y (List.mem_of_mem_head? first)
      exact (clash base ((Sel.one.inj eq).symm.trans at')).elim
    | key i =>
      have keyed : (storageAt tc s rt p).any tc.keyed = true := parent
      obtain ⟨t, base⟩ : ∃ t, storageAt tc s rt p = some t := by
        cases h : storageAt tc s rt p with
        | none => simp [h] at keyed
        | some t => exact ⟨t, rfl⟩
      simp only [selStep] at step
      split at step
      · exact (clash base (Sel.one.inj (Option.some.inj step)).symm).elim
      · cases step
    | keys i =>
      simp only [selStep, entriesAt] at step
      split at step
      · split at step
        · cases step
        · split at step <;> cases step
      · cases step
    | content =>
      simp only [selStep] at step
      split at step
      · cases step
        simp [wordPos] at word
      · cases step
    | segment t i =>
      simp only [selStep] at step
      split at step
      · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.mp step
        simp at eq
      · cases step
    | _ =>
      simp only [selStep] at step
      obtain ⟨⟨_, _, _⟩, _, eq⟩ := Option.map_eq_some_iff.mp step
      simp at eq
  | elems p es =>
    cases a with
    | index t i =>
      have base : (storageAt tc s rt p).isSome = true := by
        have fits : slotBase tc s rt (.elems p es) (.index t i) = true := parent
        simp only [slotBase, StepR.baseTy?] at fits
        cases h : storageAt tc s rt p with
        | none => simp [h] at fits
        | some _ => rfl
      obtain ⟨u, base⟩ := Option.isSome_iff_exists.mp base
      simp only [selStep] at step
      obtain ⟨y, found, eq⟩ := Option.map_eq_some_iff.mp step
      obtain ⟨k, at'⟩ := slots y (List.mem_of_getElem? found)
      exact (clash base ((Sel.one.inj eq).symm.trans at')).elim
    | measure i => exact ⟨i, rfl⟩
    | range t lo hi =>
      simp only [selStep] at step
      split at step <;> cases step
    | _ => simp [selStep] at step

/-- A written step keeps the elements of a selection slots of its base. -/
theorem fresh_slots [DecidableEq Ty] {rt : Root → Option Ty} {z y : Sel} {a : StepR Ty}
    (slots : SibsO (some z)) (step : freshStep tc val s rt z a = some y) : SibsO (some y) := by
  unfold freshStep at step
  split at step
  case isFalse => cases step
  rename_i parent
  have nd : a ≠ .deref := by
    rintro rfl
    cases z <;> simp [parentFits] at parent
  unfold formationStep at step
  split at step
  case isFalse => cases step
  cases z with
  | one q =>
    by_cases enters : a = .content
    · subst enters
      rcases ov_content_shape (tc := tc) (val := val) (st := s) (.one q) with e | ⟨_, _, _, _, e⟩ <;>
        rw [e] at step <;> cases step
      trivial
    rcases ov_one_shape (tc := tc) (val := val) (st := s) q a nd enters with e | ⟨k, rest, e⟩ | ⟨_, es, e, slots⟩ <;>
      rw [e] at step <;> cases step
    · trivial
    · exact slots
  | elems b es =>
    rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es a nd with e | ⟨x, _, e⟩ | ⟨es', sub, e⟩ |
        ⟨_, _, e⟩ <;>
      rw [e] at step <;> cases step
    · trivial
    · exact fun x mem => slots x (sub.subset mem)
    · trivial

theorem fresh_fold [DecidableEq Ty] {rt : Root → Option Ty} (ss : List (StepR Ty))
    (start : Option Sel) {y : Sel}
    (ok : ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) start = some y) :
    ss.foldl (fun o a => o.bind fun z => formationStep tc val s z a) start = some y := by
  induction ss generalizing start with
  | nil => exact ok
  | cons a ss ih =>
    rw [List.foldl_cons] at ok ⊢
    cases start with
    | none => exact ih none ok
    | some z =>
      simp only [Option.bind_some, freshStep] at ok
      split at ok
      · exact ih _ ok
      · have no : ∀ xs : List (StepR Ty),
            xs.foldl (fun o a => o.bind fun v => freshStep tc val s rt v a) (none : Option Sel) = none := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ _ h => exact h
        have impossible : (none : Option Sel) = some y := (no ss).symm.trans ok
        cases impossible

/-- A checked operand gives the same ordered selection to the overlap
proof, which only needs bounds and shape. -/
theorem fresh_resolves [DecidableEq Ty] {rt : Root → Option Ty} {c : Ctx Ty} {entry : Store}
    {act : ActId} {refs : List (String × Option Sel)} {p : RPlace Ty} {y : Sel}
    (ok : fresh c val entry s rt act refs p = some y) :
    resolvePlaceWith (formationStep c.tc val s) c.body (formationStore entry s act p.root)
      act refs p = some y := by
  rcases p with ⟨root, steps⟩
  unfold fresh resolvePlaceWith at *
  cases root with
  | refParam | constant | state => exact fresh_fold _ _ ok
  | binding r =>
    cases steps with
    | nil => exact ok
    | cons a ss =>
      cases a <;> try exact fresh_fold _ _ ok
      by_cases hr : c.body.isRef r = true
      · simp only [ite_eq_left hr] at ok ⊢
        exact fresh_fold _ _ ok
      · simp only [ite_eq_right hr] at ok ⊢
        exact fresh_fold _ _ ok

theorem primitive_leaf {q : Place} {t a : Ty} {p : Path}
    (hp : tc.primitive t = true) (h : route tc s q t p = some a) : p = [] := by
  cases p with
  | nil => rfl
  | cons => simp [route, hp] at h

theorem storage_tail {q : Place} {t a e : Ty} {p : Path}
    (el : tc.elem t = some e) (h : route tc s q t p = some a) (hne : p ≠ []) :
    ∃ j rest, p = Layout.slots :: j :: rest := by
  cases p with
  | nil => contradiction
  | cons i rest =>
    cases rest with
    | nil => simp [route, el] at h
    | cons j rest =>
      by_cases hi : i = Layout.slots
      · exact ⟨j, rest, by rw [hi]⟩
      · simp [route, el, hi] at h

/-- An edit below a storage base is disjoint from each descriptor
word. The path of the edit and the base are typed at the same root. -/
theorem outside_word {p tail : Path} {q : Place} {t a b e : Ty}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (i : Nat) (hi : i ≠ Layout.slots) : ¬ tail <+: [i] ∧ ¬ [i] <+: tail := by
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  constructor
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1.symm
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1

/-- Localize a successful nested edit, including clearing a slot. -/
theorem setAt_inside {p tail : Path} {v v' : Owned} {w : Option Owned}
    (hne : tail ≠ []) (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ x.setAt tail w = some x' := by
  induction p generalizing v v' with
  | nil => exact ⟨v, v', rfl, rfl, edit⟩
  | cons i p ih =>
    have ht : (p ++ tail).isEmpty = false := by
      cases p with
      | nil => cases tail <;> first | contradiction | rfl
      | cons => rfl
    cases v with
    | agg hp tag ps =>
      simp only [List.cons_append, Owned.setAt, ht, Bool.false_eq_true, ite_false] at edit
      cases get : ps.get? i with
      | none => simp [get] at edit
      | some c =>
        cases c with
        | none => simp [get] at edit
        | some c =>
          cases put : c.setAt (p ++ tail) w with
          | none => simp [get, put] at edit
          | some c' =>
            simp only [get, put] at edit
            obtain ⟨ps', new, rfl⟩ := WinFacts.map_some edit
            have here := WinFacts.get?_set?_self ps i (some c') ps' new
            simpa only [Owned.at?, get, here] using ih put
    | keyed s =>
      simp only [List.cons_append, Owned.setAt, ht, Bool.false_eq_true, ite_false] at edit
      cases get : s.get i with
      | none => simp [get] at edit
      | some c =>
        cases put : c.setAt (p ++ tail) w with
        | none => simp [get, put] at edit
        | some c' =>
          simp only [get, put] at edit
          obtain ⟨s', rfl, same⟩ := Sparse.set_spec edit
          simpa only [Owned.at?, get, same, ↓reduceIte] using ih put
    | _ => simp [Owned.setAt] at edit

theorem segment_inside {p tail : Path} {q : Place} {t a b e : Ty}
    {v v' : Owned} {w : Option Owned}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ SegmentSlotEdit x x' := by
  obtain ⟨x, x', old, new, inside⟩ := setAt_inside hne edit
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  exact ⟨x, x', old, new, .inr ⟨j, rest, w, inside⟩⟩

/-- Replay reads the descriptor, the enclosing aggregate for a map,
and the location of an edit within a run of segments. -/
def Observed (s u : Store) (q : Place) (a : StepR Ty) : Prop :=
  wordAt u q Layout.len = wordAt s q Layout.len ∧
  wordAt u q Layout.head = wordAt s q Layout.head ∧
  wordAt u q Layout.cap = wordAt s q Layout.cap ∧
  mapBaseKept s u q a ∧
  ∀ t i, a = .segment t i → ∃ v v', s.get? q = some (.owned v) ∧
    u.get? q = some (.owned v') ∧ SegmentSlotEdit v v'

theorem replay_step (law : LawfulCells tc) {z y : Sel} {a : StepR Ty}
    (ok : formationStep tc val s z a = some y) (hd : a ≠ .deref)
    (handle : a = .content → ∀ q, z = .one q → u.get? q = s.get? q)
    (obs : ∀ q, z = .one q → a.isSlot = true → Observed s u q a) :
    formationStep tc val u z a = some y := by
  cases z with
  | elems b es =>
    cases a <;> exact ok
  | one q =>
    by_cases enters : a = .content
    · subst enters
      simpa [formationStep, Sel.stepBound, Sel.stepShaped, selStep, handle rfl q rfl] using ok
    by_cases slot : a.isSlot = true
    · obtain ⟨len, head, cap, base, seg⟩ := obs q rfl slot
      have desc : descriptor u q = descriptor s q := by rw [descriptor, len, head, cap, descriptor]
      suffices formationStep tc val u (.one q) a = formationStep tc val s (.one q) a by
        exact this.trans ok
      suffices ((Sel.one q).stepBound tc val u a && (Sel.one q).stepShaped tc val u a) =
          ((Sel.one q).stepBound tc val s a && (Sel.one q).stepShaped tc val s a) ∧
          selStep tc val u (.one q) a = selStep tc val s (.one q) a by
        unfold formationStep
        rw [this.1, this.2]
      ·
        cases a with
        | key _ | keys _ =>
          obtain ⟨_, _, _, _, h, h'⟩ := base
          simp [Sel.stepBound, Sel.stepShaped, selStep, h, h']
        | segment t i =>
          obtain ⟨v, v', h, h', edit⟩ := seg t i rfl
          have ht : tc.segmented t = true := by
            cases ht : tc.segmented t with
            | true => rfl
            | false =>
              cases hdsc : descriptor s q <;>
                simp [formationStep, Sel.stepShaped, h, hdsc, ht] at ok
          have he := edit.extent law ht (val i)
          cases hdsc : descriptor s q <;>
            simp [Sel.stepBound, Sel.len?, Sel.stepShaped, selStep, len, desc, hdsc, h, h', ← he]
        | deref | content => contradiction
        | _ => simp [Sel.stepBound, Sel.len?, Sel.pageBound, Sel.stepShaped, Sel.lenShaped, selStep, len, desc]
    · cases a <;> first | contradiction | exact ok

/-- A known path starts at its resolved root. A suffix starts at the
selection the map gives. Indices and slices from captured elements need
no storage observation. -/
theorem replay (law : LawfulCells tc) (ss : List (StepR Ty)) {z y : Sel}
    (hd : .deref ∉ ss) (hc : .content ∉ ss) (ok : stepsFrom tc val s z ss = some y)
    (obs : ∀ n q a, ss[n]? = some a → stepsFrom tc val s z (ss.take n) = some (.one q) →
      a.isSlot = true → Observed s u q a) :
    stepsFrom tc val u z ss = some y := by
  induction ss generalizing z with
  | nil => exact ok
  | cons a ss ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some] at ok ⊢
    cases ha : formationStep tc val s z a with
    | none =>
      rw [ha] at ok
      have hn : ∀ xs : List (StepR Ty), xs.foldl
          (fun o b => o.bind fun x => formationStep tc val s x b) (none : Option Sel) = none := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ h => exact h
      rw [hn] at ok
      contradiction
    | some x =>
      rw [ha] at ok
      have head := replay_step (u := u) law ha (by rintro rfl; simp at hd)
        (fun e => (hc (List.mem_cons.mpr (.inl e.symm))).elim)
        (fun q h => obs 0 q a rfl (by rw [h]; rfl))
      rw [head]
      apply ih (z := x) (fun h => hd (List.mem_cons_of_mem a h)) (fun h => hc (List.mem_cons_of_mem a h)) ok
      intro n q b hb hq
      apply obs (n + 1) q b (by simpa using hb)
      simpa only [stepsFrom, List.take_succ_cons, List.foldl_cons, Option.bind_some, ha] using hq

/-! ## What the physical edit preserves -/

private theorem below_of_covers {p q : Place} (h : q.covers p = true) :
    ∃ tail, p = q.below tail := by
  obtain ⟨hr, tail, hp⟩ := ov_covers_iff.mp h
  refine ⟨tail, ?_⟩
  cases p
  cases q
  simpa only [Place.below, Place.mk.injEq] using And.intro hr hp.symm

private theorem below_append (q : Place) (p tail : Path) :
    (q.below p).below tail = q.below (p ++ tail) := by
  simp [Place.below, List.append_assoc]

private theorem strict_below {q p : Place} {l : Path} (eq : p = q.below l) (hn : l ≠ []) :
    q.path.length < p.path.length := by
  rw [eq]
  simp only [Place.below, List.length_append]
  cases l with
  | nil => contradiction
  | cons j l => simp only [List.length_cons]; omega

private theorem put_at_uncovered {p q : Place} {w : Option Held}
    (put : s.put p w = some u) (safe : p.covers q = false) :
    u.get? q = s.get? q ∨ ∃ v v' tail x,
      s.get? q = some (.owned v) ∧ u.get? q = some (.owned v') ∧
      p = q.below tail ∧ tail ≠ [] ∧ v.setAt tail x = some v' := by
  by_cases hc : q.covers p = true
  · obtain ⟨tail, htail⟩ := below_of_covers hc
    have hn : tail ≠ [] := by
      rintro rfl
      have eq : p = q := by simpa [Place.below] using htail
      simp [eq, ov_covers_refl] at safe
    have hp : p.path ≠ [] := by
      rw [htail]
      cases tail <;> simp_all [Place.below]
    cases ep : p.path with
    | nil => exact (hp ep).elim
    | cons i rest =>
      obtain ⟨v, v', x, hv, he, eq⟩ := FrameStep.put_cons ep put
      have hp' : p.path = q.path ++ tail := congrArg Place.path htail
      rw [← ep, hp'] at he
      obtain ⟨cv, cv', before, after, edit⟩ := setAt_inside hn he
      have hr := (ov_covers_iff.mp hc).1
      refine .inr ⟨cv, cv', tail, x, ?_, ?_, htail, hn, edit⟩
      · cases hq : q.path <;> simpa [Store.get?, hq, ← hr, hv, Owned.at?] using congrArg (Option.map Held.owned) before
      · cases hq : q.path <;>
          simpa [Store.get?, hq, eq, ← hr, Store.root?_setRoot_self, Owned.at?] using
            congrArg (Option.map Held.owned) after
  · left
    apply FrameStep.get?_put_apart put
    have hf : q.covers p = false := Bool.eq_false_iff.mpr hc
    simp [Place.overlaps, safe, hf]

/-- A proper subpath edit rebuilds its aggregate parents with the same
tag, and a map's entries with no part type. -/
private theorem partTy_setAt {v v' : Owned} {l : Path} {w : Option Owned}
    (hn : l ≠ []) (h : v.setAt l w = some v') (t : Ty) (i : Nat) :
    partTy tc t v' i = partTy tc t v i := by
  cases l with
  | nil => contradiction
  | cons j rest =>
    cases v with
    | agg hp tag ps =>
      cases rest with
      | nil =>
        obtain ⟨_, _, rfl⟩ := WinFacts.setAt_one_agg h
        rfl
      | cons k rest =>
        cases get : ps.get? j with
        | none => simp [Owned.setAt, get] at h
        | some c =>
          cases c with
          | none => simp [Owned.setAt, get] at h
          | some c =>
            cases edit : c.setAt (k :: rest) w with
            | none => simp [Owned.setAt, get, edit] at h
            | some c' =>
              obtain ⟨_, _, rfl⟩ := WinFacts.map_some
                (show (ps.set? j (some c')).map (Owned.agg hp tag) = some v' from
                  by simpa [Owned.setAt, get, edit] using h)
              rfl
    | keyed s =>
      have keyed : ∃ s', v' = .keyed s' := by
        cases rest with
        | nil =>
          simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at h
          obtain ⟨s', rfl, _⟩ := Sparse.set_spec h
          exact ⟨s', rfl⟩
        | cons k rest =>
          simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
          cases get : s.get j with
          | none => simp [get] at h
          | some c =>
            cases edit : c.setAt (k :: rest) w with
            | none => simp [get, edit] at h
            | some c' =>
              simp only [get, edit] at h
              obtain ⟨s', rfl, _⟩ := Sparse.set_spec h
              exact ⟨s', rfl⟩
      obtain ⟨s', rfl⟩ := keyed
      rfl
    | _ => simp [Owned.setAt] at h

/-- The type of part `i` of the value of type `t` at `q`, where the store holds one. -/
def partAt (tc : TypeCells Ty) (s : Store) (q : Place) (t : Ty) (i : Nat) : Option Ty :=
  match s.get? q with
  | some (.owned v) => partTy tc t v i
  | _ => none

theorem partAt_put {p q : Place} {w : Option Held} (put : s.put p w = some u)
    (safe : p.covers q = false) (t : Ty) (i : Nat) :
    partAt tc u q t i = partAt tc s q t i := by
  rcases put_at_uncovered put safe with eq | ⟨_, _, _, _, before, after, _, hn, edit⟩
  · simp [partAt, eq]
  · simpa [partAt, before, after] using partTy_setAt (tc := tc) hn edit t i

/-- A terminal position can itself be rewritten or cleared. Its type
reads only the parents on the address. -/
private theorem route_put {p dest : Place} {w : Option Held} (put : s.put p w = some u)
    (safe : p.covers dest = true → dest.path.length ≤ p.path.length) :
    ∀ (l : Path) (q : Place) (t : Ty), dest = q.below l → route tc u q t l = route tc s q t l
  | [], _, _, _ => rfl
  | i :: rest, q, t, eq => by
    have hn : p.covers q = false := by
      cases hc : p.covers q
      · rfl
      · have le := (ov_covers_iff.mp hc).2.length_le
        have lt := strict_below eq (by simp)
        have bound := safe (ov_covers_trans hc (eq ▸ ov_covers_below q (i :: rest)))
        omega
    simp only [route]
    by_cases leaf : (tc.primitive t || tc.handle t) = true
    · simp [leaf]
    · simp only [leaf, Bool.false_eq_true, ite_false]
      cases el : tc.elem t with
      | none =>
        have fold (st : Store) :
            (match st.get? q with
             | some (.owned v) => (partTy tc t v i).bind fun a => route tc st (q.below [i]) a rest
             | _ => none) =
              (partAt tc st q t i).bind fun a => route tc st (q.below [i]) a rest := by
          cases h : st.get? q with
          | none => simp [partAt, h]
          | some v => cases v <;> simp [partAt, h]
        change (match u.get? q with
          | some (.owned v) => (partTy tc t v i).bind fun a => route tc u (q.below [i]) a rest
          | _ => none) = (match s.get? q with
          | some (.owned v) => (partTy tc t v i).bind fun a => route tc s (q.below [i]) a rest
          | _ => none)
        rw [fold u, fold s, partAt_put (tc := tc) put hn]
        congr 1
        funext a
        apply route_put put safe
        rw [below_append, eq]
        rfl
      | some e =>
        cases rest with
        | nil => rfl
        | cons j tail =>
          by_cases h : (i == Layout.slots) = true
          · simp only [h, ite_true]
            apply route_put put safe
            rw [below_append, eq]
            rfl
          · simp [h]
termination_by l => l.length

theorem addressTy_put {p q : Place} {w : Option Held} {rt : Root → Option Ty}
    (put : s.put p w = some u) (safe : p.covers q = true → q.path.length ≤ p.path.length) :
    addressTy tc u rt q = addressTy tc s rt q := by
  unfold addressTy
  congr 1
  funext t
  exact route_put put safe q.path ⟨q.root, []⟩ t (by cases q; rfl)

theorem storageAt_put {p q : Place} {w : Option Held} {rt : Root → Option Ty}
    (put : s.put p w = some u) (safe : p.covers q = true → q.path.length ≤ p.path.length) :
    storageAt tc u rt q = storageAt tc s rt q := by
  unfold storageAt
  rw [addressTy_put put safe]

/-- A write that covers a word only at the word itself does not reach its
storage, so the word keeps its place. -/
theorem wordPos_put {p q : Place} {w : Option Held} {rt : Root → Option Ty}
    (put : s.put p w = some u) (safe : p.covers q = true → q.path.length ≤ p.path.length) :
    wordPos tc u rt q = wordPos tc s rt q := by
  unfold wordPos
  refine own_any_congr fun n lt => ?_
  rw [addressTy_put put]
  intro cover
  exfalso
  have lt := List.mem_range.mp lt
  obtain ⟨root, short⟩ := ov_covers_iff.mp cover
  have bound := safe (ov_covers_iff.mpr ⟨root, short.trans (List.take_prefix n _)⟩)
  have le := short.length_le
  simp only [List.length_take] at le
  omega

section
variable [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem kept_positions {strand origin : StrandId} {a : Access} {w : RowSelection Ty}
    (keep : keepsPathTests strand origin a w = true) (wr : a.kind ≠ .read) :
    (∀ p ∈ w.targets, a.place.covers p = true → p.path.length ≤ a.place.path.length) ∧
    (∀ b ∈ w.held.base, a.place.covers b = false) := by
  have ofEvent (iv : InvEv Place Root)
      (hi : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some iv) :
      (∀ p ∈ w.targets, invalidates machineRel iv p = false) ∧
        (∀ b ∈ w.held.base, rangePathEnds iv b = false) := by
    simp only [keepsPathTests, hi, Bool.and_eq_true, Bool.not_eq_true'] at keep
    constructor
    · intro p hp
      cases bad : invalidates machineRel iv p with
      | false => rfl
      | true =>
        have yes := List.any_eq_true.mpr ⟨p, hp, bad⟩
        simp [yes] at keep
    · intro b hb
      have hb' : w.held.base = some b := by simpa using hb
      simpa [hb'] using keep.2
  have wrote (he : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ =
      some (.write a.place)) :
      (∀ p ∈ w.targets, a.place.covers p = true → p.path.length ≤ a.place.path.length) ∧
      (∀ b ∈ w.held.base, a.place.covers b = false) := by
    obtain ⟨ht, hb⟩ := ofEvent _ he
    refine ⟨fun p hp hc => Nat.le_of_not_lt fun lt => ?_, hb⟩
    have above : machineRel.properPrefix a.place p = true := by
      obtain ⟨hr, hpath⟩ := ov_covers_iff.mp hc
      simp [machineRel, hr, lt, List.isPrefixOf_iff_prefix.mpr hpath]
    have bad := ht p hp
    simp [invalidates, above] at bad
  cases h : a.kind with
  | read => contradiction
  | write => exact wrote (by simp [invEvOf, h])
  | consume =>
    cases hm : a.updateTarget with
    | true => exact wrote (by simp [invEvOf, h, hm])
    | false =>
      obtain ⟨ht, hb⟩ := ofEvent (.consume a.place) (by simp [invEvOf, h, hm])
      exact ⟨fun p hp hc => by simpa [invalidates, machineRel, hc] using ht p hp, hb⟩

omit [DecidableEq Ty] in
private theorem edit_below_storage {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty} {tail : Path}
    (base : storageAt tc s rt q = some t) (here : uses q step)
    (classified : RowEdit.classified tc s rt a uses) (wr : a.kind ≠ .read)
    (eq : a.place = q.below tail) (hn : tail ≠ []) :
    ∃ j rest, tail = Layout.slots :: j :: rest := by
  obtain ⟨ty, _, e, elem⟩ := storage_facts base
  have typed_tail {p : Path} {v : Ty}
      (typed : addressTy tc s rt (q.below p) = some v) (ne : p ≠ []) :
      ∃ j rest, p = Layout.slots :: j :: rest := by
    unfold addressTy at ty typed
    cases root : rt q.root with
    | none => simp [root] at ty
    | some r =>
      simp only [root, Place.below, Option.bind_some] at ty typed
      exact storage_tail elem (route_cut ty typed) ne
  rcases classified with h | h | ⟨v, hv⟩ | ⟨b, v, _, hb, bv, avoid⟩
  · exact (wr h).elim
  · have lt := strict_below eq hn
    simp [h] at lt
  · rw [eq] at hv
    exact typed_tail hv hn
  · have same : q.root = b.root := by
      have roots := congrArg Place.root (hb.symm.trans eq)
      exact roots.symm
    have paths : b.path ++ [Layout.len] = q.path ++ tail := congrArg Place.path (hb.symm.trans eq)
    have le : q.path.length ≤ b.path.length := by
      have lt := strict_below eq hn
      simp only [hb, Place.below, List.length_append, List.length_singleton] at lt
      omega
    have subpath : q.path <+: b.path := by
      rcases ov_prefix_total q.path b.path (b.path ++ [Layout.len]) ⟨tail, paths.symm⟩ ⟨_, rfl⟩ with
        h | ⟨extra, he⟩
      · exact h
      · have len := congrArg List.length he
        simp only [List.length_append] at len
        have zero : extra.length = 0 := by omega
        rw [List.eq_nil_of_length_eq_zero zero, List.append_nil] at he
        exact ⟨[], by simp [he]⟩
    obtain ⟨l, hl⟩ := below_of_covers (ov_covers_iff.mpr ⟨same.symm, subpath⟩)
    have ne : l ≠ [] := by
      rintro rfl
      have sameBase : b = q := by simpa [Place.below] using hl
      apply avoid step
      rw [sameBase]
      exact here
    obtain ⟨bt, _, _⟩ := storage_facts bv
    obtain ⟨j, rest, ep⟩ := typed_tail (by rw [← hl]; exact bt) ne
    refine ⟨j, rest ++ [Layout.len], ?_⟩
    have epath : b.path = q.path ++ l := congrArg Place.path hl
    have splitPath : q.path ++ (Layout.slots :: j :: (rest ++ [Layout.len])) = q.path ++ tail := by
      simpa [epath, ep, List.append_assoc] using paths
    exact (List.append_cancel_left splitPath).symm

omit [DecidableEq Ty] in
private theorem descriptor_apart {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty}
    (base : storageAt tc s rt q = some t) (here : uses q step)
    (classified : RowEdit.classified tc s rt a uses) (wr : a.kind ≠ .read)
    (safe : a.place.covers q = false) (i : Nat) (word : i ≠ Layout.slots) :
    a.place.overlaps (q.below [i]) = false := by
  cases covers : q.covers a.place with
  | false =>
    have apart : a.place.overlaps q = false := by simp [Place.overlaps, safe, covers]
    exact ov_apart_of_covers apart (ov_covers_refl _) (ov_covers_below _ _)
  | true =>
    obtain ⟨tail, eq⟩ := below_of_covers covers
    have hn : tail ≠ [] := by
      rintro rfl
      have same : a.place = q := by simpa [Place.below] using eq
      simp [same, ov_covers_refl] at safe
    obtain ⟨j, rest, rfl⟩ := edit_below_storage base here classified wr eq hn
    rw [eq]
    exact ov_below_apart q [] (j :: rest) [] (Ne.symm word)

omit [DecidableEq Ty] in
theorem segment_before {q : Place} {t : Ty} {i : Sym} {y : Sel}
    (ok : formationStep tc val s (.one q) (.segment t i) = some y) :
    tc.segmented t = true ∧ ∃ v, s.get? q = some (.owned v) := by
  unfold formationStep at ok
  split at ok
  · rename_i h
    have shape := (Bool.and_eq_true_iff.mp h).2
    simp only [Sel.stepShaped] at shape
    split at shape
    · rename_i v n hh c get desc
      exact ⟨(Bool.and_eq_true_iff.mp shape).1, v, get⟩
    · contradiction
  · contradiction

omit [DecidableEq Ty] in
/-- An edit of an aggregate keeps its header and tag. -/
private theorem agg_setAt {hp : Bool} {tag : Nat} {ps : Parts} {path : Path} {w : Option Owned}
    {v' : Owned} (edit : (Owned.agg hp tag ps).setAt path w = some v') :
    ∃ ps', v' = .agg hp tag ps' := by
  cases path with
  | nil => simp [Owned.setAt] at edit
  | cons i rest =>
    cases e : rest.isEmpty with
    | true =>
      simp only [Owned.setAt, e, ite_true] at edit
      obtain ⟨ps', _, rfl⟩ := WinFacts.map_some edit
      exact ⟨ps', rfl⟩
    | false =>
      simp only [Owned.setAt, e, Bool.false_eq_true, ite_false] at edit
      cases get : ps.get? i with
      | none => simp [get] at edit
      | some c =>
        cases c with
        | none => simp [get] at edit
        | some c =>
          cases put : c.setAt rest w with
          | none => simp [get, put] at edit
          | some c' =>
            simp only [get, put] at edit
            obtain ⟨ps', _, rfl⟩ := WinFacts.map_some edit
            exact ⟨ps', rfl⟩

omit [DecidableEq Ty] in
/-- A key or key-set step is formed only at an aggregate. -/
private theorem keyed_before {q : Place} {step : StepR Ty} {y : Sel}
    (ok : formationStep tc val s (.one q) step = some y)
    (keyed : (∃ i, step = .key i) ∨ ∃ i, step = .keys i) :
    ∃ h t ps, s.get? q = some (.owned (.agg h t ps)) := by
  unfold formationStep at ok
  split at ok
  · cases get : s.get? q with
    | none => rcases keyed with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [selStep, get] at ok
    | some held =>
      cases held with
      | owned v =>
        cases v with
        | agg h t ps => exact ⟨h, t, ps, rfl⟩
        | _ => rcases keyed with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [selStep, get] at ok
      | _ => rcases keyed with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [selStep, get] at ok
  · contradiction

omit [DecidableEq Ty] in
/-- An edit away from the map's own place keeps it an aggregate with the
same header, so a keyed step reads the same base. -/
private theorem map_kept {p q : Place} {step : StepR Ty} {y : Sel}
    (ok : formationStep tc val s (.one q) step = some y)
    (effect : u = s ∨ ∃ v, s.put p v = some u ∧ p.covers q = false) : mapBaseKept s u q step := by
  have keep (keyed : (∃ i, step = .key i) ∨ ∃ i, step = .keys i) :
      ∃ h t ps ps', s.get? q = some (.owned (.agg h t ps)) ∧
        u.get? q = some (.owned (.agg h t ps')) := by
    obtain ⟨h, t, ps, get⟩ := keyed_before ok keyed
    rcases effect with rfl | ⟨v, put, safe⟩
    · exact ⟨h, t, ps, ps, get, get⟩
    rcases put_at_uncovered put safe with eq | ⟨x, x', tail, z, before, after, _, _, ed⟩
    · exact ⟨h, t, ps, ps, get, eq.trans get⟩
    · rw [get] at before
      cases before
      obtain ⟨ps', rfl⟩ := agg_setAt ed
      exact ⟨h, t, ps, ps', get, after⟩
  cases step with
  | key i => exact keep (.inl ⟨i, rfl⟩)
  | keys i => exact keep (.inr ⟨i, rfl⟩)
  | _ => trivial

def SlotObserved (tc : TypeCells Ty) (val : Valuation) (s u : Store)
    (a : Access) (q : Place) (step : StepR Ty) : Prop :=
    (a.kind ≠ .read → ∀ i ∈ [Layout.len, Layout.head, Layout.cap],
      a.place.covers (q.below [i]) = false) ∧
    wordAt u q Layout.len = wordAt s q Layout.len ∧
    wordAt u q Layout.head = wordAt s q Layout.head ∧
    wordAt u q Layout.cap = wordAt s q Layout.cap ∧
    mapBaseKept s u q step ∧
    ∀ t i, step = .segment t i → ∃ v v', s.get? q = some (.owned v) ∧
      u.get? q = some (.owned v') ∧ SegmentSlotEdit v v' ∧
      tc.segmentExtent t v (val i) = tc.segmentExtent t v' (val i)

omit [DecidableEq Ty] in
private theorem observe_slot {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty} {y : Sel}
    (law : LawfulCells tc) (base : storageAt tc s rt q = some t)
    (here : uses q step) (classified : RowEdit.classified tc s rt a uses)
    (protect : a.kind ≠ .read → a.place.covers q = false)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (ok : formationStep tc val s (.one q) step = some y) : SlotObserved tc val s u a q step := by
  have separate (wr : a.kind ≠ .read) (i : Nat) (hi : i ∈ [Layout.len, Layout.head, Layout.cap]) :
      a.place.overlaps (q.below [i]) = false := by
    apply descriptor_apart base here classified wr (protect wr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  have mapKept : mapBaseKept s u q step :=
    map_kept ok (effect.imp_right fun ⟨v, put, wr⟩ => ⟨v, put, protect wr⟩)
  refine ⟨fun wr i hi => ?_, ?_⟩
  · have apart := separate wr i hi
    exact (Bool.or_eq_false_iff.mp apart).1
  rcases effect with rfl | ⟨v, put, wr⟩
  · refine ⟨rfl, rfl, rfl, mapKept, ?_⟩
    rintro t i rfl
    obtain ⟨_, old, get⟩ := segment_before ok
    exact ⟨old, old, get, get, .inl rfl, rfl⟩
  have word (i : Nat) (hi : i ∈ [Layout.len, Layout.head, Layout.cap]) :
      wordAt u q i = wordAt s q i := by
    unfold wordAt
    rw [FrameStep.get?_put_apart put (separate wr i hi)]
  refine ⟨word _ (by simp), word _ (by simp), word _ (by simp), mapKept, ?_⟩
  rintro t i rfl
  obtain ⟨ht, old, get⟩ := segment_before ok
  rcases put_at_uncovered put (protect wr) with eq | ⟨x, x', tail, z, before, after, eq, hn, ed⟩
  · exact ⟨old, old, get, eq.trans get, .inl rfl, rfl⟩
  · obtain ⟨j, rest, rfl⟩ := edit_below_storage base here classified wr eq hn
    have slot : SegmentSlotEdit x x' := .inr ⟨j, rest, z, ed⟩
    exact ⟨x, x', before, after, slot, slot.extent law ht (val i)⟩

omit [DecidableEq Ty] in
/-- Application of the slot observation to the inverse of a marked
take. The restored store may use a different order of root bindings. -/
theorem observed_restore {rt : Root → Option Ty} {d q : Place} {t e : Ty}
    {step : StepR Ty} {y : Sel} {v : Held} {original : Store}
    (law : LawfulCells tc) (base : storageAt tc s rt q = some t)
    (typed : addressTy tc s rt d = some e) (safe : d.covers q = false)
    (put : s.put d (some v) = some u) (same : ∀ p, u.get? p = original.get? p)
    (ok : formationStep tc val s (.one q) step = some y) :
    Observed s original q step := by
  have h := observe_slot (a := {kind := .write, place := d}) (uses := fun _ _ => True)
    (step := step) (u := u) law base trivial (.inr (.inr (.inl ⟨e, typed⟩)))
    (fun _ => safe) (.inr ⟨_, put, fun h => nomatch h⟩) ok
  obtain ⟨_, len, head, cap, seg⟩ := h
  have word (i) : wordAt original q i = wordAt u q i := by simp only [wordAt, same]
  refine ⟨(word _).trans len, (word _).trans head, (word _).trans cap, ?_, ?_⟩
  · have kept := seg.1
    unfold mapBaseKept at kept ⊢
    simpa only [same] using kept
  intro a i ha
  obtain ⟨x, x', get, get', edit, _⟩ := seg.2 a i ha
  exact ⟨x, x', get, (same q).symm.trans get', edit⟩

/-! ## A walk from a resolved selection -/

def rawFrom (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (start : Option Sel) (ss : List (StepR Ty)) : Option Sel :=
  ss.foldl (ovStep tc val s) start

omit [DecidableEq Ty] in
private theorem cut_steps {ss : List (StepR Ty)} {n : Nat} {a : StepR Ty}
    (h : ss[n]? = some a) : ss = ss.take n ++ a :: ss.drop (n + 1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  calc
    ss = ss.take n ++ ss.drop n := (List.take_append_drop n ss).symm
    _ = _ := by rw [List.drop_eq_getElem_cons lt, eq]

omit [DecidableEq Ty] in
private theorem take_step {ss : List (StepR Ty)} {n : Nat} {a : StepR Ty}
    (h : ss[n]? = some a) : ss.take (n + 1) = ss.take n ++ [a] := by
  induction ss generalizing n with
  | nil => simp at h
  | cons b ss ih =>
    cases n with
    | zero => simpa using h
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simpa only [List.take_succ_cons, List.cons_append] using congrArg (b :: ·) (ih h)

def Checks (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (start : Option Sel) (ss : List (StepR Ty)) : Prop :=
  ∀ n a x, ss[n]? = some a → rawFrom tc val s start (ss.take n) = some x →
    ∃ y, formationStep tc val s x a = some y

private theorem checks_from_steps {ss : List (StepR Ty)} {x y : Sel}
    (h : stepsFrom tc val s x ss = some y) : Checks tc val s (some x) ss := by
  induction ss generalizing x with
  | nil => intro n a z hn; simp at hn
  | cons a ss ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some] at h
    cases old : formationStep tc val s x a with
    | none => rw [old, ov_formation_none] at h; contradiction
    | some next =>
      rw [old] at h
      have step := (formation_ok old).1
      intro n b z hn hz
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        change some x = some z at hz
        cases hz
        exact ⟨next, hn ▸ old⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at hn
        simp only [rawFrom, List.take_succ_cons, List.foldl_cons, step] at hz
        exact ih h n b z hn hz

private theorem checks_of_known {act : ActId} {p : RPlace Ty} {endSel : Sel}
    (hold : boundedIn (fun q => q.holds tc val s act) p = true)
    (shape : shapedAlong tc val s act p = true)
    (endOk : concretize tc val s act p = some endSel) :
    Checks tc val s (rootSel s act p.root) p.steps := by
  intro n a x hn hx
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  have hb := List.all_eq_true.mp hold n (List.mem_range.mpr lt)
  have hs := List.all_eq_true.mp shape n (List.mem_range.mpr lt)
  change concretize tc val s act (p.take n) = some x at hx
  have hs' : x.stepShaped tc val s a = true := by simpa [hn, hx] using hs
  have bound : x.stepBound tc val s a = true := by
    have len : lenOf tc val s act (p.take n) = x.len? s := by cases x <;> simp [lenOf, hx, Sel.len?]
    rw [hn] at hb
    cases a <;> cases k : x.len? s <;> simp [Query.holds, Sel.stepBound, len, k, hx] at hb ⊢ <;> exact hb
  have splitAt := cut_steps hn
  change rawFrom tc val s (rootSel s act p.root) (p.steps.take n) = some x at hx
  change rawFrom tc val s (rootSel s act p.root) p.steps = some endSel at endOk
  rw [splitAt, rawFrom, List.foldl_append] at endOk
  change (a :: p.steps.drop (n + 1)).foldl (ovStep tc val s)
    (rawFrom tc val s (rootSel s act p.root) (p.steps.take n)) = some endSel at endOk
  rw [hx, List.foldl_cons, ov_step_some] at endOk
  cases h : selStep tc val s x a with
  | none => rw [h, ov_none] at endOk; contradiction
  | some y => exact ⟨y, by simp [formationStep, bound, hs', h]⟩

omit [DecidableEq Ty] in
private theorem checked_to_bound {s : Store} {x y : Sel} {a : StepR Ty}
    (ok : formationStep tc val s x a = some y) :
    x.stepBound tc val s a = true ∧ x.stepShaped tc val s a = true := by
  unfold formationStep at ok
  split at ok
  · exact Bool.and_eq_true_iff.mp ‹_›
  · contradiction

private theorem replay_prefixes (law : LawfulCells tc) {ss : List (StepR Ty)} {start : Option Sel}
    (hd : .deref ∉ ss) (hc : .content ∉ ss) (checks : Checks tc val s start ss)
    (obs : ∀ n q a, ss[n]? = some a → rawFrom tc val s start (ss.take n) = some (.one q) →
      a.isSlot = true → Observed s u q a) :
    ∀ n, rawFrom tc val u start (ss.take n) = rawFrom tc val s start (ss.take n) := by
  induction ss generalizing start with
  | nil => intro n; simp [rawFrom]
  | cons a ss ih =>
    cases start with
    | none => intro n; unfold rawFrom; rw [ov_none, ov_none]
    | some x =>
      obtain ⟨y, old⟩ := checks 0 a x rfl rfl
      have new := replay_step (u := u) law old (by rintro rfl; simp at hd)
        (fun e => (hc (List.mem_cons.mpr (.inl e.symm))).elim)
        (fun q eq slot => obs 0 q a rfl (by rw [← eq]; rfl) slot)
      have before := (formation_ok old).1
      have after := (formation_ok new).1
      have checksTail : Checks tc val s (some y) ss := by
        intro n b z hn hz
        apply checks (n + 1) b z (by simpa using hn)
        simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, before] using hz
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        simp only [rawFrom, List.take_succ_cons, List.foldl_cons, before, after]
        exact ih (fun he => hd (List.mem_cons_of_mem a he)) (fun he => hc (List.mem_cons_of_mem a he)) checksTail
          (fun i q b hi hq => obs (i + 1) q b (by simpa using hi)
            (by simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, before] using hq)) n

private theorem typed_at_step {rt : Root → Option Ty} {ss : List (StepR Ty)} {start : Option Sel}
    (typed : basesTyped tc val s rt start ss = true) {n : Nat} {a : StepR Ty} {z : Sel}
    (hn : ss[n]? = some a) (hz : rawFrom tc val s start (ss.take n) = some z) :
    RowEdit.slotBase tc s rt z a = true := by
  induction ss generalizing start n with
  | nil => simp at hn
  | cons step ss ih =>
    cases start with
    | none => simp [basesTyped] at typed
    | some x =>
      simp only [basesTyped, Bool.and_eq_true] at typed
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        change some x = some z at hz
        cases hz
        exact hn ▸ typed.1
      | succ n =>
        apply ih typed.2 (by simpa using hn)
        simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, ov_step_some] using hz

private theorem sibs_at_prefix (wf : rangesWellFormed s = true) {ss : List (StepR Ty)}
    {start : Option Sel} (h : SibsO start) : SibsO (rawFrom tc val s start ss) := by
  induction ss generalizing start with
  | nil => exact h
  | cons a ss ih => exact ih (ov_sibs_step wf h a)

private theorem encloses_at_prefix {ss p tail : List (StepR Ty)} {start : Option Sel}
    {w : RowSelection Ty} (eq : ss = p ++ tail) (hd : .deref ∉ ss)
    (hen : Joins.Encloses (rawFrom tc val s start ss) w.targets w.held.base) :
    Joins.Encloses (rawFrom tc val s start p) w.targets w.held.base := by
  subst ss
  rw [rawFrom, List.foldl_append] at hen
  exact Joins.enclose_prefix _ _ (fun a ha eq => hd (eq ▸ List.mem_append.mpr (.inr ha))) hen

omit [DecidableEq Ty] in
/-- A selection holds a place or, where its range is empty, a base. -/
private theorem holds_some {w : RowSelection Ty} (held : w.held.targets = some w.targets) :
    ∃ q, q ∈ w.targets ∨ w.held.base.map RunBase.toPlace = some q := by
  cases x : w.held with
  | owned => simp [x, Held.targets] at held
  | ref p =>
    have ht : w.targets = [p] := by simpa [x, Held.targets, eq_comm] using held
    exact ⟨p, .inl (by simp [ht])⟩
  | range b es => exact ⟨b, .inr rfl⟩

omit [DecidableEq Ty] in
/-- An addressed place is outside every frozen value where the roots of such
values have no type. -/
theorem ClosedTypes.outside {rt : Root → Option Ty} (closed : ClosedTypes rt) {q : Place} {t : Ty}
    (typed : addressTy tc s rt q = some t) : q.root.isFrozen = false := by
  obtain ⟨r, path⟩ := q
  cases r with
  | frozen o => simp [addressTy, closed o] at typed
  | _ => rfl

omit [DecidableEq Ty] in
theorem ClosedTypes.rooted {rt : Root → Option Ty} (closed : ClosedTypes rt) {r : Root}
    (typed : ∃ T, rt r = some T) : r.isFrozen = false := by
  obtain ⟨T, typed⟩ := typed
  cases r with
  | frozen o => rw [closed o] at typed; cases typed
  | _ => rfl

/-- So does a qualified reference select places outside every frozen value. -/
theorem known_outside {rt : Root → Option Ty} {act : ActId} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (known : w.Known tc val act s rt b h) (closed : ClosedTypes rt) : w.Outside := by
  obtain ⟨_, held, _, _, qualified, _⟩ := known
  obtain ⟨t, z, _, sel, placed⟩ := qualified_placed qualified
  cases x : w.held with
  | owned => simp [x, Held.targets] at held
  | ref p =>
    have ht : w.targets = [p] := by simpa [x, Held.targets, eq_comm] using held
    obtain rfl : Sel.one p = z := by simpa [x, Held.sel?] using sel
    refine ⟨fun q hq => ?_, fun b hb => by simp [x, Held.base] at hb⟩
    rw [ht] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact closed.rooted (placed_of_selection placed).rooted
  | range b es =>
    have ht : es = w.targets := by simpa [x, Held.targets] using held
    obtain rfl : Sel.elems b es = z := by simpa [x, Held.sel?] using sel
    have typed : selectionTyped tc s rt t (.elems b es) = true := by simpa [selectionPlaced] using placed
    obtain ⟨_, _, base, _, _, _, slots⟩ := range_types typed
    refine ⟨fun q hq => closed.outside (slots q (ht ▸ hq)), fun c hc => ?_⟩
    obtain rfl : b = c := by simpa [x, Held.base] using hc
    exact closed.outside (storage_facts base).1

/-- So such a reference is into no frozen value. -/
theorem known_unfrozen {rt : Root → Option Ty} {act : ActId} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (known : w.Known tc val act s rt b h) (closed : ClosedTypes rt) : w.held.intoFrozen = false := by
  have out := known_outside known closed
  have targets := known.2.1
  cases x : w.held with
  | owned => rfl
  | ref p =>
    rw [x] at targets
    exact out.1 p (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)
  | range b es => exact out.2 b (by rw [x]; rfl)

theorem known_not_frozen {rt : Root → Option Ty} {act : ActId} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (known : w.Known tc val act s rt b h) (closed : ClosedTypes rt) (frozen : HeldFrozen s act b h) : False := by
  obtain ⟨held, stored, inside, _⟩ := frozen
  obtain rfl : w.held = held := Option.some.inj (known.1.symm.trans stored)
  rw [known_unfrozen known closed] at inside
  cases inside

/-- The steps to such a selection enter no frozen value. -/
theorem no_content {start : Option Sel} {ss : List (StepR Ty)} {w : RowSelection Ty}
    (hd : .deref ∉ ss) (out : w.Outside)
    (hen : Joins.Encloses (ss.foldl (ovStep tc val s) start) w.targets w.held.base)
    (held : w.held.targets = some w.targets) : .content ∉ ss := by
  obtain ⟨q, hq⟩ := holds_some held
  exact Joins.no_content (fun _ ha eq => hd (eq ▸ ha)) hen hq (out.all q hq)

omit [DecidableEq Ty] in
private theorem encloses_one {o : Option Sel} {q : Place} {w : RowSelection Ty}
    (out : w.Outside) (hen : Joins.Encloses o w.targets w.held.base)
    (strict : ∀ p, ovCell o p → q.covers p = true ∧ q.path.length < p.path.length)
    (base : ∀ b es, o = some (.elems b es) → q.covers b = true) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  have below p (h : Joins.Under o p) : q.covers p = true ∧ q.path.length < p.path.length := by
    obtain ⟨x, hx, hxp⟩ := h
    have ⟨hq, hlt⟩ := strict x hx
    exact ⟨ov_covers_trans hq hxp, Nat.lt_of_lt_of_le hlt (ov_covers_iff.mp hxp).2.length_le⟩
  refine ⟨fun p hp => below p (hen.1 p hp (out.1 p hp)), ?_⟩
  intro b hb
  have eq : w.held.base = some b := by simpa using hb
  rcases hen.2 b eq (out.2 b hb) with under | ⟨z, es, he, hp, _⟩
  · exact (below _ under).1
  · rw [← hp]
    exact base z es he

omit [DecidableEq Ty] in
private theorem encloses_slots {q : RunBase} {es : List Place} {w : RowSelection Ty}
    (out : w.Outside) (hen : Joins.Encloses (some (.elems q es)) w.targets w.held.base) (slots : SlotsOf q es) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  apply encloses_one out hen
  · intro p hp
    rcases ov_cell_elems.mp hp with mem | ⟨_, n, rfl⟩
    · obtain ⟨k, rfl⟩ := slots p mem
      exact ⟨ov_covers_below _ _, strict_below rfl (by simp)⟩
    · exact ⟨ov_covers_below _ _, strict_below rfl (by simp)⟩
  · intro b es eq
    cases eq
    exact ov_covers_refl _

private theorem encloses_after_step {q : Place} {a : StepR Ty} {w : RowSelection Ty}
    (hd : a ≠ .deref) (hc : a ≠ .content) (out : w.Outside)
    (hen : Joins.Encloses (selStep tc val s (.one q) a) w.targets w.held.base)
    (held : w.held.targets = some w.targets) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd hc with h | ⟨k, rest, h⟩ | ⟨_, es, h, slots⟩
  · rw [h] at hen
    cases x : w.held with
    | owned => simp [x, Held.targets] at held
    | ref p =>
      have ht : w.targets = [p] := by simpa [x, Held.targets, eq_comm] using held
      obtain ⟨_, hm, _⟩ := hen.1 p (by simp [ht]) (out.1 p (by simp [ht]))
      exact (ov_cell_none hm).elim
    | range b es =>
      rcases hen.2 b (by simp [x, Held.base]) (out.2 b (by simp [x, Held.base])) with ⟨_, hm, _⟩ | ⟨_, _, eq, _, _⟩
      · exact (ov_cell_none hm).elim
      · cases eq
  · rw [h] at hen
    apply encloses_one out hen
    · intro p hp
      have eq := ov_cell_one.mp hp
      subst p
      exact ⟨ov_covers_below _ _, strict_below rfl (by simp)⟩
    · intro b es eq
      cases eq
  · rw [h] at hen
    exact encloses_slots out hen slots

omit [DecidableEq Ty] in
private theorem protected_ancestor {a : Access} {w : RowSelection Ty}
    {strand origin : StrandId} {q : Place}
    (keep : keepsPathTests strand origin a w = true)
    (ht : ∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length)
    (hb : ∀ b ∈ w.held.base, q.covers b = true)
    (held : w.held.targets = some w.targets) :
    ((∃ p ∈ w.targets, q.covers p = true) ∨ ∃ b ∈ w.held.base, q.covers b = true) ∧
    (a.kind ≠ .read → a.place.covers q = false) := by
  have existsPlace : w.targets ≠ [] ∨ ∃ b ∈ w.held.base, q.covers b = true := by
    cases eq : w.held with
    | owned => simp [eq, Held.targets] at held
    | ref p =>
      have eq' : w.targets = [p] := by simpa [eq, Held.targets, eq_comm] using held
      exact .inl (by simp [eq'])
    | range b es =>
      have hm : b ∈ w.held.base := by simp [eq, Held.base]
      exact .inr ⟨b, by simp [Held.base], hb b hm⟩
  have covers : (∃ p ∈ w.targets, q.covers p = true) ∨ ∃ b ∈ w.held.base, q.covers b = true := by
    rcases existsPlace with ne | hr
    · cases eq : w.targets with
      | nil => exact (ne eq).elim
      | cons p ps =>
        have hp : p ∈ w.targets := by simp [eq]
        exact .inl ⟨p, by simp, (ht p hp).1⟩
    · exact .inr hr
  refine ⟨covers, fun wr => ?_⟩
  obtain ⟨pt, pb⟩ := kept_positions keep wr
  cases hc : a.place.covers q with
  | false => rfl
  | true =>
    rcases covers with ⟨p, hp, _⟩ | ⟨b, hb', cover⟩
    · obtain ⟨cover, lt⟩ := ht p hp
      have le := (ov_covers_iff.mp hc).2.length_le
      have bound := pt p hp (ov_covers_trans hc cover)
      omega
    · have bad := pb b hb'
      rw [ov_covers_trans hc cover] at bad
      contradiction

def Uses (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (start : Option Sel) (ss : List (StepR Ty)) (q : Place) (a : StepR Ty) : Prop :=
  a.isSlot = true ∧ ∃ n, ss[n]? = some a ∧ rawFrom tc val s start (ss.take n) = some (.one q)

/-- A projection from one place puts the selected targets strictly below
it and keeps every captured range base at or below it. -/
theorem projected_encloses {start : Option Sel} {ss : List (StepR Ty)} {w : RowSelection Ty}
    {q : Place} {a : StepR Ty} {n : Nat}
    (hd : .deref ∉ ss) (out : w.Outside)
    (hen : Joins.Encloses (ss.foldl (ovStep tc val s) start) w.targets w.held.base)
    (held : w.held.targets = some w.targets)
    (step : ss[n]? = some a)
    (base : (ss.take n).foldl (ovStep tc val s) start = some (.one q)) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  have after := encloses_at_prefix (s := s) (tc := tc) (val := val) (start := start)
    (show ss = ss.take (n + 1) ++ ss.drop (n + 1) from (List.take_append_drop _ _).symm) hd hen
  rw [take_step step, rawFrom, List.foldl_append] at after
  change Joins.Encloses (ovStep tc val s ((ss.take n).foldl (ovStep tc val s) start) a)
    w.targets w.held.base at after
  rw [base, ov_step_some] at after
  exact encloses_after_step (fun he => hd (he ▸ List.mem_of_getElem? step))
    (fun he => no_content hd out hen held (he ▸ List.mem_of_getElem? step)) out after held

/-- What a step that selects slots of a storage at one place selects: nothing,
or places among the slots. -/
private theorem slot_shape (q : Place) (a : StepR Ty) (slot : a.isSlot = true) :
    selStep tc val s (.one q) a = none ∨
      (∃ k, selStep tc val s (.one q) a = some (.one (q.below [Layout.slots, k]))) ∨
      ∃ (start : Option Nat) (es : List Place),
        selStep tc val s (.one q) a = some (.elems ⟨q, start⟩ es) ∧ SlotsOf q es := by
  have nd : a ≠ .deref := by
    rintro rfl
    cases slot
  have nc : a ≠ .content := by
    rintro rfl
    cases slot
  cases a with
  | deref | field | payload | measure | content => cases slot
  | key i =>
    rcases ov_sel_key (tc := tc) (val := val) (st := s) q i with e | e
    · exact .inl e
    · exact .inr (.inl ⟨_, e⟩)
  | index t i =>
    cases hd : descriptor s q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inl ⟨_, ov_sel_index hd t i⟩)
  | _ =>
    rcases ov_one_shape (tc := tc) (val := val) (st := s) q _ nd nc with e | ⟨k, rest, e⟩ | e
    · exact .inl e
    · simp only [selStep, entriesAt] at e
      repeat' split at e
      all_goals first
        | cases e
        | (obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.mp e; simp at eq)
        | simp at e
    · exact .inr (.inr e)

/-- A step into the slots of the storage at one place puts the selected
targets among them, or, of entries a key set selects, among the map's lengths. -/
theorem projected_slots {start : Option Sel} {ss : List (StepR Ty)} {w : RowSelection Ty}
    {q : Place} {a : StepR Ty} {n : Nat} (hd : .deref ∉ ss) (out : w.Outside)
    (hen : Joins.Encloses (ss.foldl (ovStep tc val s) start) w.targets w.held.base)
    (step : ss[n]? = some a) (slot : a.isSlot = true)
    (base : (ss.take n).foldl (ovStep tc val s) start = some (.one q)) :
    ∀ p ∈ w.targets, ∃ k, Layout.slots ≤ k ∧ (q.below [k]).covers p = true := by
  have after := encloses_at_prefix (s := s) (tc := tc) (val := val) (start := start)
    (show ss = ss.take (n + 1) ++ ss.drop (n + 1) from (List.take_append_drop _ _).symm) hd hen
  rw [take_step step, rawFrom, List.foldl_append] at after
  change Joins.Encloses (ovStep tc val s ((ss.take n).foldl (ovStep tc val s) start) a)
    w.targets w.held.base at after
  rw [base, ov_step_some] at after
  intro p hp
  obtain ⟨x, hx, covers⟩ := after.1 p hp (out.1 p hp)
  have among {i k : Nat} (part : Layout.slots ≤ i) (eq : x = q.below [i, k]) :
      ∃ i, Layout.slots ≤ i ∧ (q.below [i]).covers p = true := by
    rw [eq, below_two] at covers
    exact ⟨i, part, ov_covers_trans (ov_covers_below _ _) covers⟩
  rcases slot_shape (tc := tc) (val := val) (s := s) q a slot with e | ⟨k, e⟩ | ⟨_, es, e, slots⟩
  · rw [e] at hx
    exact (ov_cell_none hx).elim
  · rw [e] at hx
    exact among (Nat.le_refl _) (ov_cell_one.mp hx)
  · rw [e] at hx
    rcases ov_cell_elems.mp hx with mem | ⟨_, n, eq⟩
    · obtain ⟨k, eq⟩ := slots x mem
      exact among (Nat.le_refl _) eq
    · exact among (by decide) eq

private theorem observe_walk {rt : Root → Option Ty} {a : Access} {act : ActId} {w : RowSelection Ty}
    {strand origin : StrandId} {start : Option Sel} {ss : List (StepR Ty)}
    {uses : Place → StepR Ty → Prop}
    (law : LawfulCells tc) (typed : basesTyped tc val s rt start ss = true)
    (hd : .deref ∉ ss) (out : w.Outside) (checks : Checks tc val s start ss)
    (hen : Joins.Encloses (rawFrom tc val s start ss) w.targets w.held.base)
    (held : w.held.targets = some w.targets) (keep : keepsPathTests strand origin a w = true)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (root : rootSel s act w.loc.root = rootSel u act w.loc.root)
    (classified : RowEdit.classified tc s rt a uses)
    (included : ∀ q step, Uses tc val s start ss q step → uses q step) :
    (∀ q step, Uses tc val s start ss q step → a.kind ≠ .read → a.place.covers q = false) ∧
    w.observedAt tc val act (Uses tc val s start ss) s u a := by
  have one (q) (step) (use : Uses tc val s start ss q step) :
      (a.kind ≠ .read → a.place.covers q = false) ∧
      ((∃ p ∈ w.targets, q.covers p = true) ∨ ∃ b ∈ w.held.base, q.covers b = true) ∧
      SlotObserved tc val s u a q step := by
    obtain ⟨slot, n, hn, hq⟩ := use
    obtain ⟨ht, hb⟩ := projected_encloses hd out hen held hn hq
    have ⟨covers, safe⟩ := protected_ancestor keep ht hb held
    have bt : ∃ t, storageAt tc s rt q = some t := by
      have base := typed_at_step typed hn hq
      rcases ov_baseTy_of_isSlot slot with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, ht⟩
      · cases h : storageAt tc s rt q with
        | none => simp [RowEdit.slotBase, h] at base
        | some t => exact ⟨t, rfl⟩
      · cases h : storageAt tc s rt q with
        | none => simp [RowEdit.slotBase, h] at base
        | some t => exact ⟨t, rfl⟩
      · refine ⟨t, ?_⟩
        cases step with
        | key _ | keys _ => cases ht
        | _ => first | simpa [RowEdit.slotBase, ht, beq_iff_eq] using base | cases ht
    obtain ⟨t, bt⟩ := bt
    obtain ⟨_, ok⟩ := checks n step (.one q) hn hq
    exact ⟨safe, covers, observe_slot law bt (included q step ⟨slot, n, hn, hq⟩) classified safe effect ok⟩
  exact ⟨fun q step h => (one q step h).1, root, fun q step h => (one q step h).2⟩

omit [DecidableEq Ty] in
private theorem observed_step {a : Access} {act : ActId} {w : RowSelection Ty}
    {start : Option Sel} {ss : List (StepR Ty)}
    (obs : w.observedAt tc val act (Uses tc val s start ss) s u a)
    (n : Nat) (q : Place) (step : StepR Ty) (hn : ss[n]? = some step)
    (hq : rawFrom tc val s start (ss.take n) = some (.one q)) (slot : step.isSlot = true) :
    Observed s u q step := by
  obtain ⟨_, _, len, head, cap, base, seg⟩ := obs.2 q step ⟨slot, n, hn, hq⟩
  exact ⟨len, head, cap, base, fun t i h => by
    obtain ⟨v, v', hv, hv', edit, _⟩ := seg t i h
    exact ⟨v, v', hv, hv', edit⟩⟩

private theorem typed_replay {rt : Root → Option Ty} {ss : List (StepR Ty)} {start : Option Sel}
    (typed : basesTyped tc val s rt start ss = true)
    (eq : ∀ n, rawFrom tc val u start (ss.take n) = rawFrom tc val s start (ss.take n))
    (slot : ∀ n a z, ss[n]? = some a → rawFrom tc val s start (ss.take n) = some z →
      RowEdit.slotBase tc u rt z a = RowEdit.slotBase tc s rt z a) :
    basesTyped tc val u rt start ss = true := by
  induction ss generalizing start with
  | nil => rfl
  | cons a ss ih =>
    cases start with
    | none => simp [basesTyped] at typed
    | some x =>
      simp only [basesTyped, Bool.and_eq_true] at typed ⊢
      have head : selStep tc val u x a = selStep tc val s x a := by
        simpa only [rawFrom, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil, ov_step_some] using eq 1
      refine ⟨(slot 0 a x rfl rfl).trans typed.1, ?_⟩
      rw [head]
      apply ih typed.2
      · intro n
        simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, ov_step_some, head] using eq (n + 1)
      · intro n b z hb hz
        exact slot (n + 1) b z (by simpa using hb)
          (by simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, ov_step_some] using hz)

private theorem slot_types_kept {rt : Root → Option Ty} {start : Option Sel}
    {ss : List (StepR Ty)} {w : RowSelection Ty} {a : Access} {strand origin : StrandId}
    (wf : rangesWellFormed s = true) (startSibs : SibsO start)
    (hd : .deref ∉ ss) (out : w.Outside)
    (hen : Joins.Encloses (rawFrom tc val s start ss) w.targets w.held.base)
    (hold : w.held.targets = some w.targets) (keep : keepsPathTests strand origin a w = true)
    (safe : ∀ q step, Uses tc val s start ss q step → a.kind ≠ .read → a.place.covers q = false)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read) :
    ∀ n step z, ss[n]? = some step → rawFrom tc val s start (ss.take n) = some z →
      RowEdit.slotBase tc u rt z step = RowEdit.slotBase tc s rt z step := by
  intro n step z hn hz
  rcases effect with rfl | ⟨v, put, wr⟩
  · rfl
  have elems (q : RunBase) (es : List Place) (hz : rawFrom tc val s start (ss.take n) = some (.elems q es)) :
      storageAt tc u rt q = storageAt tc s rt q := by
    have hs := sibs_at_prefix (tc := tc) (val := val) wf startSibs (ss := ss.take n)
    rw [hz] at hs
    have hp := encloses_at_prefix (s := s) (tc := tc) (val := val)
      (start := start) (show ss = ss.take n ++ ss.drop n from (List.take_append_drop _ _).symm)
      hd hen
    rw [hz] at hp
    obtain ⟨ht, hb⟩ := encloses_slots out hp hs
    have hq := (protected_ancestor keep ht hb hold).2 wr
    exact storageAt_put (tc := tc) (rt := rt) (q := q) put (by simp [hq])
  have crossed : step ≠ .content := fun e => no_content hd out hen hold (e ▸ List.mem_of_getElem? hn)
  cases hty : step.baseTy? with
  | none =>
    cases z with
    | one q =>
      have kept (slot : step.isSlot = true) : storageAt tc u rt q = storageAt tc s rt q :=
        storageAt_put (tc := tc) (rt := rt) (q := q) put (by simp [safe q step ⟨slot, n, hn, hz⟩ wr])
      cases step with
      | key _ => simp only [RowEdit.slotBase, kept rfl]
      | keys _ => simp only [RowEdit.slotBase, kept rfl]
      | content => exact (crossed rfl).elim
      | _ => simp [RowEdit.slotBase, hty]
    | elems q es =>
      cases step with
      | measure _ => simp only [RowEdit.slotBase, elems q es hz]
      | _ => simp [RowEdit.slotBase, hty]
  | some t =>
    cases z with
    | one q =>
      have hq := safe q step ⟨ov_isSlot_of_baseTy hty, n, hn, hz⟩ wr
      have same := storageAt_put (tc := tc) (rt := rt) (q := q) put (by simp [hq])
      cases step with
      | content => exact (crossed rfl).elim
      | _ => simp only [RowEdit.slotBase, hty, same]
    | elems q es => simp only [RowEdit.slotBase, hty, elems q es hz]

private theorem walk_kept {rt : Root → Option Ty} {a : Access} {act : ActId} {w : RowSelection Ty}
    {strand origin : StrandId} {start : Option Sel} {ss : List (StepR Ty)}
    {uses : Place → StepR Ty → Prop}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true) (sibs : SibsO start)
    (typed : basesTyped tc val s rt start ss = true)
    (hd : .deref ∉ ss) (out : w.Outside) (checks : Checks tc val s start ss)
    (hen : Joins.Encloses (rawFrom tc val s start ss) w.targets w.held.base)
    (hold : w.held.targets = some w.targets) (keep : keepsPathTests strand origin a w = true)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (root : rootSel s act w.loc.root = rootSel u act w.loc.root)
    (classified : RowEdit.classified tc s rt a uses)
    (included : ∀ q step, Uses tc val s start ss q step → uses q step) :
    (∀ q step, Uses tc val s start ss q step → a.kind ≠ .read → a.place.covers q = false) ∧
    w.observedAt tc val act (Uses tc val s start ss) s u a ∧
    basesTyped tc val u rt start ss = true ∧ Checks tc val u start ss ∧
    (∀ n, rawFrom tc val u start (ss.take n) = rawFrom tc val s start (ss.take n)) := by
  have hc : .content ∉ ss := no_content hd out hen hold
  obtain ⟨safe, obs⟩ := observe_walk law typed hd out checks hen hold keep effect root classified included
  have step := observed_step obs
  have eq := replay_prefixes law hd hc checks step
  refine ⟨safe, obs, typed_replay typed eq (slot_types_kept wf sibs hd out hen hold keep safe effect), ?_, eq⟩
  intro n a x hn hx
  rw [eq] at hx
  obtain ⟨y, ok⟩ := checks n a x hn hx
  exact ⟨y, replay_step law ok (fun e => hd (e ▸ List.mem_of_getElem? hn))
    (fun e => (hc (e ▸ List.mem_of_getElem? hn)).elim)
    (fun q e slot => step n q a hn (e ▸ hx) slot)⟩

private theorem raw_eq_steps {ss : List (StepR Ty)} {x : Sel}
    (checks : Checks tc val s (some x) ss) : rawFrom tc val s (some x) ss = stepsFrom tc val s x ss := by
  induction ss generalizing x with
  | nil => rfl
  | cons a ss ih =>
    obtain ⟨y, ok⟩ := checks 0 a x rfl rfl
    have step := (formation_ok ok).1
    simp only [rawFrom, stepsFrom, List.foldl_cons, Option.bind_some, step, ok]
    apply ih
    intro n b z hb hz
    exact checks (n + 1) b z (by simpa using hb)
      (by simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, step] using hz)

omit [DecidableEq Ty] in
private theorem prefix_present {start : Option Sel} {ss : List (StepR Ty)} {n : Nat}
    {a : StepR Ty} {y : Sel} (hn : ss[n]? = some a)
    (finish : rawFrom tc val s start ss = some y) :
    ∃ z, rawFrom tc val s start (ss.take n) = some z := by
  cases eq : rawFrom tc val s start (ss.take n) with
  | some z => exact ⟨z, rfl⟩
  | none =>
    have splitAt := cut_steps hn
    rw [splitAt, rawFrom, List.foldl_append] at finish
    change (a :: ss.drop (n + 1)).foldl (ovStep tc val s)
      (rawFrom tc val s start (ss.take n)) = some y at finish
    rw [eq, ov_none] at finish
    contradiction

omit [DecidableEq Ty] in
private theorem bounded_of_checks {act : ActId} {p : RPlace Ty} {l : Loc Ty} {y : Sel}
    (hp : p = l.known) (finish : concretize tc val s act p = some y)
    (checks : Checks tc val s (rootSel s act p.root) p.steps) :
    l.boundedAt tc val s act = true := by
  rw [Loc.boundedAt, ← hp, Bool.and_eq_true]
  have localCheck (n : Nat) (hn : n < p.steps.length) :
      ∃ z, concretize tc val s act (p.take n) = some z ∧
        z.stepBound tc val s p.steps[n] = true ∧ z.stepShaped tc val s p.steps[n] = true := by
    have ha : p.steps[n]? = some p.steps[n] := List.getElem?_eq_getElem hn
    obtain ⟨z, hz⟩ := prefix_present ha finish
    obtain ⟨_, ok⟩ := checks n _ z ha hz
    exact ⟨z, hz, checked_to_bound ok⟩
  refine ⟨?_, ?_⟩
  · simp only [boundedIn, List.all_eq_true, List.mem_range]
    intro n hn
    obtain ⟨z, hz, hb, _⟩ := localCheck n hn
    have len : lenOf tc val s act (p.take n) = z.len? s := by cases z <;> simp [lenOf, hz, Sel.len?]
    rw [List.getElem?_eq_getElem hn]
    generalize p.steps[n] = a at *
    cases a <;> cases k : z.len? s <;> simp [Query.holds, Sel.stepBound, len, k, hz] at hb ⊢ <;> exact hb
  · simp only [shapedAlong, List.all_eq_true, List.mem_range]
    intro n hn
    obtain ⟨z, hz, _, hs⟩ := localCheck n hn
    simp [List.getElem?_eq_getElem hn, hz, hs]

/-! ## Keeping the reference and its location -/

private theorem with_root_kept {act : ActId} {a : Access} {name : String} {r : SRoot}
    (bindings : RowEdit.bindingsKept act name r a)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read) :
    u.root? (.binding act name) = s.root? (.binding act name) ∧
      rootSel s act r = rootSel u act r := by
  rcases effect with rfl | ⟨v, put, wr⟩
  · exact ⟨rfl, rfl⟩
  rcases bindings with h | ⟨holder, root⟩
  · exact (wr h).elim
  obtain ⟨x, he, _⟩ := FrameStep.put_root put
  have same (key : Root) (hne : a.place.root ≠ key) : u.root? key = s.root? key := by
    rw [he, Store.root?_setRoot_other _ _ (Ne.symm hne)]
  refine ⟨same _ holder, ?_⟩
  cases r with
  | binding | constant => rfl
  | refParam n => simp [rootSel, same _ root]
  | state n => simp [rootSel, same _ root]

private theorem held_qualified_kept {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty}
    {w : RowSelection Ty} {a : Access} {strand origin : StrandId}
    (keep : keepsPathTests strand origin a w = true) (targets : w.held.targets = some w.targets)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (qualified : w.held.qualified tc s rt b h = true) :
    w.held.qualified tc u rt b h = true := by
  rcases effect with rfl | ⟨v, put, wr⟩
  · exact qualified
  obtain ⟨ht, hb⟩ := kept_positions keep wr
  cases x : w.held with
  | owned => simp [x, Held.targets] at targets
  | ref p =>
    have eq : w.targets = [p] := by simpa [x, Held.targets, eq_comm] using targets
    have tx := addressTy_put (tc := tc) (rt := rt) put (ht p (by simp [eq]))
    have wx := wordPos_put (tc := tc) (rt := rt) put (ht p (by simp [eq]))
    cases hd : b.decl? h.name with
    | none => simp [x, Held.qualified, hd] at qualified
    | some decl =>
      obtain ⟨t, mode⟩ := decl
      cases mode <;> simp [x, Held.qualified, Held.sel?, RowEdit.selectionPlaced,
        RowEdit.selectionTyped, hd, tx, wx] at qualified ⊢ <;> exact qualified
  | range p es =>
    have hp := hb p (by simp [x, Held.base])
    have tx := storageAt_put (tc := tc) (rt := rt) (q := p) put (by simp [hp])
    cases hd : b.decl? h.name with
    | none => simp [x, Held.qualified, hd] at qualified
    | some decl =>
      obtain ⟨t, mode⟩ := decl
      cases mode <;> simp [x, Held.qualified, Held.sel?, RowEdit.selectionPlaced,
        RowEdit.selectionTyped, hd, tx] at qualified ⊢ <;> exact qualified

omit [DecidableEq Ty] in
private theorem words_of_known {act : ActId} {a : Access} {h : Holder Ty} {w : RowSelection Ty}
    (bindings : RowEdit.bindingsKept act h.name w.loc.root a) (hd : .deref ∉ w.loc.known.steps)
    (safe : ∀ q step, w.loc.knownStorageStep tc val s act q step →
      a.kind ≠ .read → a.place.covers q = false)
    (obs : w.observedAt tc val act (w.loc.knownStorageStep tc val s act) s u a) :
    wordsKept tc val s act h.name a w = true := by
  have offRoot (key : Root) (hn : a.place.root ≠ key) (p : Place) (hp : p.root = key) :
      a.place.covers p = false := by
    apply Bool.eq_false_iff.mpr
    intro cover
    exact hn ((ov_covers_iff.mp cover).1.symm.trans hp)
  rcases bindings with read | ⟨hold, root⟩
  · simp [wordsKept, read]
  by_cases hr : a.kind = .read
  · simp [wordsKept, hr]
  have noHold := offRoot _ hold (Place.binding act h.name) rfl
  have notRead : (a.kind == .read) = false := by cases h : a.kind <;> simp_all
  simp only [wordsKept, notRead, Bool.false_or, noHold, Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨p, hp, cover⟩ := List.any_eq_true.mp bad
  unfold selectionReads at hp
  rcases List.mem_append.mp hp with head | steps
  · have rootEq : w.loc.known.root = w.loc.root := by cases w.loc <;> rfl
    rw [rootEq] at head
    cases er : w.loc.root with
    | binding | constant => simp [er] at head
    | refParam n =>
      have eq : p = Place.binding act (entryName n) := by simpa [er] using head
      subst p
      have hn : a.place.root ≠ .binding act (entryName n) := by simpa [er] using root
      rw [offRoot _ hn (Place.binding act (entryName n)) rfl] at cover
      contradiction
    | state n =>
      have eq : p = Place.binding act n := by simpa [er] using head
      subst p
      have hn : a.place.root ≠ .binding act n := by simpa [er] using root
      rw [offRoot _ hn (Place.binding act n) rfl] at cover
      contradiction
  · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp steps
    cases eq : concretize tc val s act (w.loc.known.take i) with
    | none => simp [eq] at hp
    | some z =>
      cases z with
      | elems b es => simp [eq] at hp
      | one q =>
        cases hk : w.loc.known.steps[i]? with
        | none => simp [eq, hk] at hp
        | some step =>
          have word (slot : step.isSlot = true) (hdw : ∃ j ∈ [Layout.len, Layout.head, Layout.cap], p = q.below [j]) :
              False := by
            obtain ⟨j, hj, rfl⟩ := hdw
            have excluded := (obs.2 q step ⟨slot, i, hk, eq⟩).2.1 hr j hj
            rw [excluded] at cover
            contradiction
          cases step with
          | deref => exact hd (List.mem_of_getElem? hk)
          | field | payload | measure | content => simp [eq, hk] at hp
          | key k =>
            simp only [eq, hk, List.mem_append] at hp
            rcases hp with pm | pm
            · exact word rfl (by simpa using pm)
            · have same : p = q := by simpa using pm
              have excluded := safe q (.key k) ⟨rfl, i, hk, eq⟩ hr
              simp [same, excluded] at cover
          | keys k =>
            simp only [eq, hk, List.mem_append] at hp
            rcases hp with pm | pm
            · exact word rfl (by simpa using pm)
            · have same : p = q := by simpa using pm
              have excluded := safe q (.keys k) ⟨rfl, i, hk, eq⟩ hr
              simp [same, excluded] at cover
          | segment t i' =>
            simp only [eq, hk, List.mem_append] at hp
            rcases hp with pm | pm
            · exact word rfl (by simpa using pm)
            · have same : p = q := by simpa using pm
              have excluded := safe q (.segment t i') ⟨rfl, i, hk, eq⟩ hr
              simp [same, excluded] at cover
          | index | range | page | segAll | part =>
            exact word rfl (by simpa [eq, hk] using hp)

omit [DecidableEq Ty] in
theorem held_selection {w : RowSelection Ty} (held : w.held.targets = some w.targets) :
    ∃ x, w.held.sel? = some x ∧ x.places = w.targets ∧ x.base? = w.held.base := by
  cases h : w.held with
  | owned => simp [h, Held.targets] at held
  | ref p =>
    exact ⟨.one p, rfl, by simpa [h, Held.targets, Sel.places] using held, rfl⟩
  | range b es =>
    exact ⟨.elems b es, rfl, by simpa [h, Held.targets, Sel.places] using held, rfl⟩

private theorem selects_iff {h : Held} {x : Sel} : h.selects x = true ↔ h.sel? = some x := by
  cases h <;> cases x <;> simp [Held.selects, Held.sel?, beq_iff_eq]

omit [DecidableEq Ty] in
private theorem location_of_replay {act : ActId} {w : RowSelection Ty} (out : w.Outside)
    (held : locHolds tc val s act w.loc w.targets w.held.base = true)
    (same : concretize tc val u act w.loc.known = concretize tc val s act w.loc.known)
    (bound : w.loc.boundedAt tc val u act = true) :
    locHolds tc val u act w.loc w.targets w.held.base = true := by
  have selects := (Bool.and_eq_true_iff.mp held).1
  exact Bool.and_eq_true_iff.mpr ⟨Joins.selects_moved_outside same out.all selects, bound⟩

/-- One edit keeps the known path of a selection it protects, whatever its
place's activation. -/
theorem known_kept {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty}
    {a : Access} {act : ActId} {w : RowSelection Ty} {strand origin : StrandId}
    {uses : Place → StepR Ty → Prop}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (hd : .deref ∉ w.loc.known.steps) (bindings : RowEdit.bindingsKept act h.name w.loc.root a)
    (keep : keepsPathTests strand origin a w = true) (out : w.Outside) (before : w.Known tc val act s rt b h)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (classified : RowEdit.classified tc s rt a uses)
    (included : ∀ q step, w.loc.knownStorageStep tc val s act q step → uses q step) :
    wordsKept tc val s act h.name a w = true ∧
      w.observedAt tc val act (w.loc.knownStorageStep tc val s act) s u a ∧
      w.Known tc val act u rt b h := by
  obtain ⟨holder, targets, member, holds, qualified, typed⟩ := before
  obtain ⟨bindingEq, rootEq⟩ := with_root_kept bindings effect
  have startEq : rootSel s act w.loc.known.root = rootSel u act w.loc.known.root := by
    cases hl : w.loc <;> simpa only [hl, Loc.known, Loc.root] using rootEq
  obtain ⟨sel, bound⟩ := Bool.and_eq_true_iff.mp holds
  have enclose := Joins.encloses_of_selects sel
  obtain ⟨x, _, hp, hb⟩ := held_selection targets
  obtain ⟨last, finish⟩ := RowComparison.present
    (show Joins.EnclosesIn s (concretize tc val s act w.loc.known) x.places x.base? by
      rw [hp, hb]; exact Joins.enclosed_of_selects sel)
  obtain ⟨bounds, shapes⟩ := Bool.and_eq_true_iff.mp bound
  have checks := checks_of_known bounds shapes finish
  obtain ⟨safe, obs, typedAfter, checksAfter, same⟩ := walk_kept law wf
    (ov_root_sibs (act := act) wf w.loc.known.root).1 typed hd out checks enclose targets keep effect
    rootEq classified included
  have lastEq : concretize tc val u act w.loc.known = concretize tc val s act w.loc.known := by
    simp only [ov_conc_fold, ← startEq]
    simpa only [rawFrom, List.take_length] using same w.loc.known.steps.length
  have boundAfter := bounded_of_checks rfl (lastEq.trans finish)
    (show Checks tc val u (rootSel u act w.loc.known.root) w.loc.known.steps by
      rw [← startEq]; exact checksAfter)
  exact ⟨words_of_known bindings hd safe obs, obs, bindingEq.trans holder, targets, member,
    location_of_replay out holds lastEq boundAfter, held_qualified_kept keep targets effect qualified,
    by simpa only [Loc.knownTyped, ← startEq] using typedAfter⟩

private theorem edit_effect {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} (step : RowAdvance reach row s a added next u) :
    u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read := by
  rcases step.storeEffect with ⟨same, _⟩ | ⟨v, put, wr, _⟩
  · exact .inl same
  · exact .inr ⟨v, put, wr⟩

/-- An access preserves the known path of a surviving reference using
the declarations, the edit class and the protected positions. -/
theorem rowEditKnown {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty}
    {act : ActId} {strand origin : StrandId} {w : RowSelection Ty}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (step : RowAdvance reach row s a added next u)
    (hd : .deref ∉ w.loc.known.steps) (bindings : RowEdit.bindingsKept act h.name w.loc.root a)
    (keep : keepsPathTests strand origin a w = true) (out : w.Outside) (before : w.Known tc val act s rt b h)
    (classified : RowEdit.classified tc s rt a (w.loc.knownStorageStep tc val s act)) :
    wordsKept tc val s act h.name a w = true ∧
      w.observedAt tc val act (w.loc.knownStorageStep tc val s act) s u a ∧
      w.Known tc val act u rt b h :=
  known_kept law wf hd bindings keep out before (edit_effect step) classified (fun _ _ h => h)

/-- The walk of a cover's suffix from the selection its identity stands for:
its steps are checked, its slot bases are typed, and it ends at what the
reference holds. -/
private theorem suffix_walk {rt : Root → Option Ty} {w : RowSelection Ty} {G : TargetMap}
    {p : RPlace Ty} {id : Nat × String} {ss : List (StepR Ty)} {crossed : PathCrossings} {start : Sel}
    (hold : w.held.targets = some w.targets) (hl : w.loc = .cover p id ss crossed) (hm : G id = some start)
    (old : w.loc.typedBelow tc val s rt G w.held = true) :
    start.wellFormed = true ∧ ∃ y, stepsFrom tc val s start ss = some y ∧
      Checks tc val s (some start) ss ∧ rawFrom tc val s (some start) ss = some y ∧
      (w.held.targets.any fun ts => y.matchesCapture ss ts w.held.base) = true ∧
      basesTyped tc val s rt (some start) ss = true ∧
      Joins.Encloses (rawFrom tc val s (some start) ss) w.targets w.held.base := by
  simp only [hl, hm, Loc.typedBelow, Bool.and_eq_true] at old
  obtain ⟨rd, tst⟩ := old
  simp only [Loc.readsBelow, hm, Bool.and_eq_true] at rd
  obtain ⟨well, rd⟩ := rd
  cases fin : stepsFrom tc val s start ss with
  | none => simp [fin] at rd
  | some y =>
    simp only [fin] at rd
    have checks := checks_from_steps fin
    have raw := (raw_eq_steps checks).trans fin
    obtain ⟨x, hx, hp, hb⟩ := held_selection hold
    have captured : y.matchesCapture ss x.places x.base? = true := by
      have kept := rd
      rw [hold, Option.any_some, ← hp, ← hb] at kept
      exact kept
    have pre : x.IsPrefix y := Sel.matchesCapture_prefix captured
    refine ⟨well, y, rfl, checks, raw, rd, tst, ?_⟩
    rw [raw, ← hp, ← hb]
    refine ⟨fun q hq _ => ⟨q, .inl (pre.places_subset hq), ov_covers_refl _⟩, fun q hq _ => ?_⟩
    rw [pre.base_eq] at hq
    cases y with
    | one => cases hq
    | elems b es => cases hq; exact .inr ⟨_, es, rfl, rfl, rfl⟩

/-- A step of a cover's suffix taken from one place leaves every target
strictly below that place, and a range's base at or below it. -/
theorem suffix_encloses {rt : Root → Option Ty} {w : RowSelection Ty} {G : TargetMap}
    {p : RPlace Ty} {id : Nat × String} {ss : List (StepR Ty)} {crossed : PathCrossings}
    {start : Sel} {q : Place} {a : StepR Ty} {n : Nat}
    (hold : w.held.targets = some w.targets) (out : w.Outside) (resolved : w.loc.suffixResolved)
    (old : w.loc.typedBelow tc val s rt G w.held = true)
    (hl : w.loc = .cover p id ss crossed) (hm : G id = some start) (step : ss[n]? = some a)
    (base : stepsFrom tc val s start (ss.take n) = some (.one q)) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
      ∀ b ∈ w.held.base, q.covers b = true := by
  obtain ⟨_, _, _, _, _, _, _, hen⟩ := suffix_walk hold hl hm old
  have hd : .deref ∉ ss := by simpa [hl, Loc.suffixResolved] using resolved
  exact projected_encloses hd out hen hold step ((raw_eq_steps (checks_from_steps base)).trans base)

private theorem suffix_kept {rt : Root → Option Ty} {act : ActId} {w : RowSelection Ty} {a : Access}
    {strand origin : StrandId} {G : TargetMap}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (hold : w.held.targets = some w.targets) (out : w.Outside) (resolved : w.loc.suffixResolved)
    (keep : keepsPathTests strand origin a w = true)
    (old : w.loc.typedBelow tc val s rt G w.held = true)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (root : rootSel s act w.loc.root = rootSel u act w.loc.root)
    (classified : RowEdit.classified tc s rt a (w.loc.storageStep tc val s act G))
    (obsKnown : w.observedAt tc val act (w.loc.knownStorageStep tc val s act) s u a) :
    w.observations tc val act G s u a ∧ w.loc.typedBelow tc val u rt G w.held = true := by
  cases hl : w.loc with
  | path p =>
    refine ⟨⟨root, ?_⟩, by simp [Loc.typedBelow, Loc.readsBelow]⟩
    intro q a step
    rcases step with known | ⟨_, a', id, suf, _, start, n, eq, _⟩
    · exact obsKnown.2 _ _ known
    · simp [hl] at eq
  | cover p id ss _ =>
    have hd : .deref ∉ ss := by simpa [hl, Loc.suffixResolved] using resolved
    cases hm : G id with
    | none => simp [hl, hm, Loc.typedBelow, Loc.readsBelow] at old
    | some start =>
      obtain ⟨well, y, fin, checks, raw, rd, tst, hen⟩ := suffix_walk hold hl hm old
      have sibs : SibsO (some start) := by
        cases start with
        | one => trivial
        | elems q es => exact (ov_range_ok (r := q.root) (keys := []) well).1
      have incl (q : Place) (a : StepR Ty) (use : Uses tc val s (some start) ss q a) :
          w.loc.storageStep tc val s act G q a := by
        obtain ⟨slot, n, hn, hq⟩ := use
        have tailChecks : Checks tc val s (some start) (ss.take n) := by
          intro i b z hi hz
          have ilt := (List.getElem?_eq_some_iff.mp hi).1
          have lt : i < n := by simp at ilt; omega
          apply checks i b z
          · simpa [List.getElem?_take, lt] using hi
          · simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] using hz
        exact .inr ⟨slot, p, id, ss, _, start, n, hl, hm, hn, (raw_eq_steps tailChecks).symm.trans hq⟩
      obtain ⟨_, obs, typed, checksAfter, same⟩ := walk_kept law wf sibs tst hd out checks hen
        hold keep effect root classified incl
      have routed : stepsFrom tc val u start ss = some y := by
        rw [← raw_eq_steps checksAfter]
        have eq : rawFrom tc val u (some start) ss = rawFrom tc val s (some start) ss := by
          simpa only [List.take_length] using same ss.length
        exact eq.trans raw
      refine ⟨⟨root, ?_⟩, ?_⟩
      · intro q a h
        rcases h with known | ⟨slot, p', id', ss', _, start', n, hloc, hmap, hn, hq⟩
        · exact obsKnown.2 _ _ known
        · rw [hl] at hloc
          cases hloc
          rw [hm] at hmap
          cases hmap
          have rawAt : rawFrom tc val s (some start) (ss.take n) = some (.one q) :=
            (raw_eq_steps (checks_from_steps hq)).trans hq
          exact obs.2 q a ⟨slot, n, hn, rawAt⟩
      · simp [Loc.typedBelow, Loc.readsBelow, hm, well, routed, rd, typed]

/-- One edit keeps the witness of a selection it protects, whatever its
place's activation. -/
theorem witness_kept {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty} {a : Access} {act : ActId}
    {w : RowSelection Ty} {strand origin : StrandId} {G : TargetMap}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (hd : .deref ∉ w.loc.known.steps) (suffix : w.loc.suffixResolved)
    (bindings : RowEdit.bindingsKept act h.name w.loc.root a)
    (keep : keepsPathTests strand origin a w = true) (out : w.Outside)
    (before : w.Witness tc val act G s rt b h)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (classified : RowEdit.classified tc s rt a (w.loc.storageStep tc val s act G)) :
    wordsKept tc val s act h.name a w = true ∧ w.observations tc val act G s u a ∧
      w.Witness tc val act G u rt b h := by
  obtain ⟨words, obsKnown, known⟩ := known_kept law wf hd bindings keep out before.1 effect classified
    (fun _ _ h => .inl h)
  obtain ⟨obs, suffixAfter⟩ := suffix_kept law wf before.1.2.1 out suffix keep before.2
    effect obsKnown.1 classified obsKnown
  exact ⟨words, obs, known, suffixAfter⟩

/-- One row advance keeps the root a location starts at, where it writes no
binding the root reads. -/
theorem root_kept {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} {act : ActId} {r : SRoot} (step : RowAdvance reach row s a added next u)
    (apart : a.kind = .read ∨ ∀ x, (r = .refParam x → a.place.root ≠ .binding act (entryName x)) ∧
      (r = .state x → a.place.root ≠ .binding act x)) :
    rootSel s act r = rootSel u act r := by
  rcases edit_effect step with rfl | ⟨v, put, wr⟩
  · rfl
  rcases apart with h | apart
  · exact (wr h).elim
  obtain ⟨x, he, _⟩ := FrameStep.put_root put
  have same (key : Root) (hne : a.place.root ≠ key) : u.root? key = s.root? key := by
    rw [he, Store.root?_setRoot_other _ _ (Ne.symm hne)]
  cases r with
  | binding | constant => rfl
  | refParam n => simp [rootSel, same _ ((apart n).1 rfl)]
  | state n => simp [rootSel, same _ ((apart n).2 rfl)]

omit [DecidableEq Ty] in
/-- One row advance keeps the type of a place it writes neither above nor
at. -/
theorem address_kept {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} {rt : Root → Option Ty} {q : Place} (step : RowAdvance reach row s a added next u)
    (apart : a.kind = .read ∨ a.place.covers q = false) :
    addressTy tc u rt q = addressTy tc s rt q := by
  rcases edit_effect step with rfl | ⟨v, put, wr⟩
  · rfl
  rcases apart with h | apart
  · exact (wr h).elim
  exact addressTy_put put (fun c => by rw [apart] at c; cases c)

omit [DecidableEq Ty] in
/-- A place of a handle's type has no typed place below it. -/
theorem handle_leaf {rt : Root → Option Ty} {q : Place} {t b : Ty} {l : Path}
    (typed : addressTy tc s rt q = some t) (handle : tc.handle t = true)
    (below : addressTy tc s rt (q.below l) = some b) : l = [] := by
  unfold addressTy at typed below
  cases hT : rt q.root with
  | none => simp [hT] at typed
  | some T =>
    simp only [hT, Option.bind_some] at typed
    simp only [Place.below, hT, Option.bind_some, route_append typed] at below
    cases l with
    | nil => rfl
    | cons i rest => simp [route, handle] at below

omit [DecidableEq Ty] in
/-- An edit keeps the handle at a place it does not cover: it writes a whole
binding, a typed place or a word of a storage, and none of these lies below a
handle. -/
theorem handle_put {rt : Root → Option Ty} {p q : Place} {t : Ty} {v : Option Held} (put : s.put p v = some u)
    (typed : addressTy tc s rt q = some t) (handle : tc.handle t = true) (apart : p.covers q = false)
    (edit : p.path = [] ∨ (∃ t', addressTy tc s rt p = some t') ∨
      ∃ b i, p = b.below [i] ∧ ∃ t', storageAt tc s rt b = some t') : u.get? q = s.get? q := by
  rcases put_at_uncovered put apart with same | ⟨_, _, tail, _, _, _, eq, ne, _⟩
  · exact same
  exfalso
  rcases edit with whole | ⟨t', at'⟩ | ⟨b, i, at', t', storage⟩
  · rw [eq] at whole
    exact ne (List.append_eq_nil_iff.mp whole).2
  · rw [eq] at at'
    exact ne (handle_leaf typed handle at')
  · obtain ⟨front, last, rfl⟩ := (List.eq_nil_or_concat tail).resolve_left ne
    rw [eq] at at'
    have root : q.root = b.root := by
      have := congrArg Place.root at'
      exact this
    have path : (q.path ++ front) ++ [last] = b.path ++ [i] := by
      have := congrArg Place.path at'
      simpa [Place.below, List.append_assoc] using this
    have here : b = q.below front := by
      cases b
      cases q
      simpa only [Place.below, Place.mk.injEq] using And.intro root.symm (List.append_inj_left' path rfl).symm
    obtain ⟨address, plain, _⟩ := storage_facts storage
    rw [here] at address
    obtain rfl := handle_leaf typed handle address
    rw [show q.below [] = q by simp [Place.below], typed] at address
    rw [← Option.some.inj address, handle, Bool.or_true] at plain
    cases plain

omit [DecidableEq Ty] in
/-- One row advance keeps such a handle. -/
theorem handle_kept {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} {rt : Root → Option Ty} {q : Place} {t : Ty} (step : RowAdvance reach row s a added next u)
    (typed : addressTy tc s rt q = some t) (handle : tc.handle t = true) (apart : a.place.covers q = false)
    (edit : a.place.path = [] ∨ (∃ t', addressTy tc s rt a.place = some t') ∨
      ∃ b i, a.place = b.below [i] ∧ ∃ t', storageAt tc s rt b = some t') : u.get? q = s.get? q := by
  rcases edit_effect step with rfl | ⟨v, put, _⟩
  · rfl
  · exact handle_put put typed handle apart edit

/-- One edit keeps what a location selects, whatever holds the selection: no
binding or declaration is read of it. A key set a reference depends on is
such a selection (`KeySets.Reads`). -/
theorem selection_edit {a : Access} {rt : Root → Option Ty} {act : ActId} {strand origin : StrandId}
    {w : RowSelection Ty} {G : TargetMap}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (hd : .deref ∉ w.loc.known.steps) (nd : w.loc.suffixResolved)
    (hold : w.held.targets = some w.targets) (out : w.Outside)
    (root : rootSel s act w.loc.root = rootSel u act w.loc.root)
    (keep : keepsPathTests strand origin a w = true)
    (holds : locHolds tc val s act w.loc w.targets w.held.base = true)
    (typed : w.loc.knownTyped tc val s rt act = true)
    (below : w.loc.typedBelow tc val s rt G w.held = true)
    (classified : RowEdit.classified tc s rt a (w.loc.storageStep tc val s act G)) :
    locHolds tc val u act w.loc w.targets w.held.base = true ∧
      w.loc.knownTyped tc val u rt act = true ∧ w.loc.typedBelow tc val u rt G w.held = true := by
  have startEq : rootSel s act w.loc.known.root = rootSel u act w.loc.known.root := by
    cases hl : w.loc <;> simpa only [hl, Loc.known, Loc.root] using root
  obtain ⟨sel, bound⟩ := Bool.and_eq_true_iff.mp holds
  have enclose := Joins.encloses_of_selects sel
  obtain ⟨x, _, hp, hb⟩ := held_selection hold
  obtain ⟨last, finish⟩ := RowComparison.present
    (show Joins.EnclosesIn s (concretize tc val s act w.loc.known) x.places x.base? by
      rw [hp, hb]; exact Joins.enclosed_of_selects sel)
  obtain ⟨bounds, shapes⟩ := Bool.and_eq_true_iff.mp bound
  have checks := checks_of_known bounds shapes finish
  obtain ⟨_, obs, typedAfter, checksAfter, same⟩ := walk_kept law wf
    (ov_root_sibs (act := act) wf w.loc.known.root).1 typed hd out checks enclose hold keep effect
    root classified (fun _ _ h => .inl h)
  have lastEq : concretize tc val u act w.loc.known = concretize tc val s act w.loc.known := by
    simp only [ov_conc_fold, ← startEq]
    simpa only [rawFrom, List.take_length] using same w.loc.known.steps.length
  have boundAfter := bounded_of_checks rfl (lastEq.trans finish)
    (show Checks tc val u (rootSel u act w.loc.known.root) w.loc.known.steps by
      rw [← startEq]; exact checksAfter)
  exact ⟨location_of_replay out holds lastEq boundAfter,
    by simpa only [Loc.knownTyped, ← startEq] using typedAfter,
    (suffix_kept law wf hold out nd keep below effect root classified obs).2⟩

/-- One row advance keeps what a location selects (`selection_edit`). -/
theorem selection_kept {P : Type} {reach : StrandReach} {row next : Row P} {a : Access}
    {added : List RowEvent} {rt : Root → Option Ty} {act : ActId} {strand origin : StrandId}
    {w : RowSelection Ty} {G : TargetMap}
    (law : LawfulCells tc) (wf : rangesWellFormed s = true)
    (step : RowAdvance reach row s a added next u)
    (hd : .deref ∉ w.loc.known.steps) (nd : w.loc.suffixResolved)
    (hold : w.held.targets = some w.targets) (out : w.Outside)
    (root : rootSel s act w.loc.root = rootSel u act w.loc.root)
    (keep : keepsPathTests strand origin a w = true)
    (holds : locHolds tc val s act w.loc w.targets w.held.base = true)
    (typed : w.loc.knownTyped tc val s rt act = true)
    (below : w.loc.typedBelow tc val s rt G w.held = true)
    (classified : RowEdit.classified tc s rt a (w.loc.storageStep tc val s act G)) :
    locHolds tc val u act w.loc w.targets w.held.base = true ∧
      w.loc.knownTyped tc val u rt act = true ∧ w.loc.typedBelow tc val u rt G w.held = true :=
  selection_edit law wf (edit_effect step) hd nd hold out root keep holds typed below classified

/-- One row advance preserves the known path and the same mapped witness
under the physical edit and protection conditions. -/
theorem rowEditWalk : RowEditWalk := by
  intro P Ty _ tc val rt b act strand origin r row next s u a added h w
    law wf step hd binds keep out
  refine ⟨rowEditKnown law wf step hd binds keep out, ?_⟩
  intro G witness suffix classified
  exact witness_kept law wf hd suffix binds keep out witness (edit_effect step) classified

end

/-- Each selected field comes from the common snapshot. Earlier
bindings of the name do not participate in the uniqueness check. -/
theorem select_source [DecidableEq Ty] (st : AState Ty) (p : RPlace Ty) (v : Nat) (bs : List (String × Nat))
    (unique : (bs.map Prod.fst).Nodup) (h : Holder Ty)
    (member : h ∈ (selectRef st p v bs).holders) (name : h.name ∈ bs.map Prod.fst) :
    ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
      h.targets = (resolve st p).map (·.extend [.payload v i]) ∧
      h.dependencies = dependenciesOf st (p.extend [.payload v i]) := by
  let put := fun (s : AState Ty) (b : String × Nat) =>
    let step := [.payload v b.2]
    s.bindRef b.1 ((resolve st p).map (·.extend step)) { places := lengthSubjects st (p.extend step) } false
      (dependenciesOf st (p.extend step))
  have untouched : ∀ (xs : List (String × Nat)) (s : AState Ty), h.name ∉ xs.map Prod.fst →
      h ∈ (xs.foldl put s).holders → h ∈ s.holders := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hm => hm
    | cons b xs ih =>
      intro s hn hm
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      have hh := ih (put s b) hn.2 hm
      simp only [put, AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hh
      rcases hh with h' | rfl
      · exact h'.1
      · exact (hn.1 rfl).elim
  suffices ∀ init, h ∈ (bs.foldl put init).holders →
      ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
        h.targets = (resolve st p).map (·.extend [.payload v i]) ∧
        h.dependencies = dependenciesOf st (p.extend [.payload v i]) from this st member
  clear member
  intro init member
  induction bs generalizing init with
  | nil => simp at name
  | cons b bs ih =>
    obtain ⟨x, i⟩ := b
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.map_cons, List.mem_cons] at name
    by_cases hx : x = h.name
    · subst x
      have hh := untouched bs (put init (h.name, i)) unique.1 member
      simp [put, AState.bindRef] at hh
      exact ⟨i, by simp, congrArg Holder.targets hh, congrArg Holder.dependencies hh⟩
    · have rest : h.name ∈ bs.map Prod.fst := name.resolve_left (Ne.symm hx)
      obtain ⟨j, hj, hts⟩ := ih (init := put init (x, i)) unique.2 rest member
      exact ⟨j, by simp [hx, hj], hts⟩

section
variable {C P : Type} [Code C P] [DecidableEq Ty] {d : RowRun C P Ty}

/-- The static description immediately before an event has resolved both
walks. No assumption about its survival at the end of the node is needed. -/
theorem prefix_good {pre : List (Ev Ty)} (hp : pre <+: d.node.evs) :
    Joins.Good (fun _ => True) (d.captures pre).input := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atWhole).1
  have hi := Realized.ins_of_stateAt d.body d.state
  rw [(pass.atNode hj).before] at hi
  have good : Joins.Good (fun _ => True) d.input :=
    Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt hj).1
  unfold RowRun.captures capturesThrough
  apply Joins.fold_inv (fun s : CaptureState Ty => Joins.Good (fun _ => True) s.input) good
  intro s hs e he
  have mem : e ∈ ((d.b.nodes[d.j]?).getD {}).evs := by
    rw [d.atWhole]
    exact d.mem_whole (hp.subset he)
  exact hs.event d.context e (pass.formed.2 d.j hj e mem)

theorem witness_resolved {pre : List (Ev Ty)} {h : Holder Ty} {l : Loc Ty}
    (hp : pre <+: d.node.evs) (hm : h ∈ (d.captures pre).input.holders) (hl : l ∈ h.targets) :
    .deref ∉ l.known.steps ∧ l.suffixResolved := by
  have facts := (prefix_good hp).holders.paths h hm l hl
  exact ⟨fun he => facts.known _ he rfl, facts.suffix⟩

theorem selected_known {h : Holder Ty} {w : RowSelection Ty} {es : List RowEvent}
    (hs : RowSelected d h s es w) :
    w.Known d.R.tc (d.R.val d.m d.f) d.f.act s (d.R.rootTy d.st.frames s) d.b h :=
  ⟨hs.root, hs.places, hs.member, hs.selection, hs.2⟩

end

/-- The row induction combines the binding theorem with the two access theorems. -/
theorem compose (induct : RowSharingInduction) (distinct : FramesDistinct)
    (compare : RowComparisonSound) (prefixes : RowPrefixCorrespondence)
    (binding : RowBindingShares) (access : RowEditShares) (pops : RowPopShares) :
    RowKeepsSharing ∧ RowCoversApart ∧ RowCallApart :=
  (induct distinct compare prefixes binding access pops).2

/-- Calls also use the first conclusion, before the argument accesses
and at the end of the row. -/
theorem boundaries (induct : RowSharingInduction) (distinct : FramesDistinct)
    (compare : RowComparisonSound) (prefixes : RowPrefixCorrespondence)
    (binding : RowBindingShares) (access : RowEditShares) (pops : RowPopShares) :
    RowBoundaryWitnesses :=
  (induct distinct compare prefixes binding access pops).1

end Kernel.RowEdit
