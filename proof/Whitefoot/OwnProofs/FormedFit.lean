module

public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.SlotFilled

/-!
# What a formation's steps select exists and fits (part L4, block D, part 4c)

A freshly written step reads the value or the descriptor at the place it
starts from (`RowEdit.freshStep`), so where that place fits its address type
the part or slot the step selects exists and fits too. `walk` carries this
over the steps of a written place, for the selected places `F` holds of, such as
those of one root or those above a given place: from a start whose places of
`F` exist and fit but under the holes `K`, each place of `F` the steps select
that has an address type exists and fits but under `K`. A step reads a place under a hole as well, and
there it needs the place's fit without the hole: `Restart` states that
premise, which a row gives at an event boundary.
-/

@[expose] public section


namespace Kernel.FormedFit

open RowHeldFit
open RowLastBinding (below_below)

variable {Ty : Type} {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {val : Valuation}

/-- A place with an address type exists and fits it but under the holes `K`,
and a descriptor word exists and fits the word's type so. -/
structure Good (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (K : List Place) (q : Place) : Prop where
  part : ∀ u, RowEdit.addressTy tc s rt q = some u →
    s.placeExists q = true ∧ holdsFitExcept tc s u q K = true
  word : RowEdit.wordPos tc s rt q = true →
    s.placeExists q = true ∧ holdsFitExcept tc s tc.word q K = true
  occ : s.holds q = true ∨ slotFilled tc s rt q = true

theorem Good.of_both {K : List Place} {q : Place} (occ : s.holds q = true ∨ slotFilled tc s rt q = true)
    (h : ∀ u, s.placeExists q = true ∧ holdsFitExcept tc s u q K = true) : Good tc s rt K q :=
  ⟨fun u _ => h u, fun _ => h _, occ⟩

/-- What a good place satisfies at the type it is placed at. -/
theorem good_at {K : List Place} {q : Place} {u : Ty} (h : Good tc s rt K q)
    (here : RowEdit.addressTy tc s rt q = some u ∨ (u = tc.word ∧ RowEdit.wordPos tc s rt q = true)) :
    s.placeExists q = true ∧ holdsFitExcept tc s u q K = true := by
  rcases here with ty | ⟨rfl, word⟩
  · exact h.part u ty
  · exact h.word word


/-- A place `F` holds of, at or under a hole of `K`, that holds a value or is a
filled slot fits its address type with no hole. -/
def Restart (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (F : Place → Prop) (K : List Place) :
    Prop :=
  ∀ q u, F q → s.placeExists q = true → (s.holds q = true ∨ slotFilled tc s rt q = true) →
    RowEdit.addressTy tc s rt q = some u → (exemptUnder q K).contains [] = true →
    holdsFitExcept tc s u q [] = true

/-- A place in the value of a frozen object is good where it is there and holds
a value, and the whole value fits the object's type. -/
theorem Good.within [DecidableEq Ty] (law : LawfulCells tc) {o : ObjId} {T : Ty} {v : Owned}
    (top : rt (.frozen o) = some T) (value : s.root? (.frozen o) = some (.owned v)) (fit : fitsTy tc T v = true)
    {z : Place} (root : z.root = .frozen o) (there : s.placeExists z = true) (held : s.holds z = true) :
    Good tc s rt [] z := by
  have whole : holdsFitExcept tc s T ⟨.frozen o, []⟩ [] = true :=
    holdsFit_mk (k := v.size + 1) (by simpa [Store.get?] using value) (by simpa [exemptUnder, fitsTy] using fit)
  have ta : RowEdit.addressTy tc s rt ⟨.frozen o, []⟩ = some T := by simp [RowEdit.addressTy, top, RowEdit.route]
  refine ⟨fun u tu => ⟨there, project law whole ta tu (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) (ancestors there)
    (.inl held)⟩, fun word => ?_, .inl held⟩
  obtain ⟨y, ws, t, rfl, path, ty⟩ := wordPos_iff.mp word
  have less : 0 < ws.length := by
    rcases (wordPath_shape path).2 with ⟨i, rfl, _⟩ | ⟨n, e, rfl, _⟩ <;> simp
  have prior : ∀ n, n ≤ y.path.length → s.holds ⟨y.root, y.path.take n⟩ = true := by
    intro n le
    have h := ancestors there n (by simp only [Place.below, List.length_append]; omega)
    simpa only [Place.below, List.take_append_of_le_length le] using h
  have hy : s.holds y = true := by simpa only [List.take_length] using prior y.path.length (Nat.le_refl _)
  exact ⟨there, word_fit law path (project law whole ta ty (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩)
    (fun n lt => prior n (Nat.le_of_lt lt)) (.inl hy))⟩

/-- A place good with no hole is good whatever is exempt. -/
theorem Good.weaken {K : List Place} {q : Place} (h : Good tc s rt [] q) : Good tc s rt K q :=
  ⟨fun u hu => ⟨(h.part u hu).1, holdsFit_mono (by simp) (h.part u hu).2⟩,
    fun hw => ⟨(h.word hw).1, holdsFit_mono (by simp) (h.word hw).2⟩, h.occ⟩

/-! ## Parts that exist -/

theorem partsFit_length {F : Ty → Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts), partsFitF F ps k fs parts = true →
      parts.length = fs.length
  | _, [], .nil, _ => rfl
  | _, [], .full _ _, h => by simp [partsFitF] at h
  | _, [], .vacant _, h => by simp [partsFitF] at h
  | _, _ :: _, .nil, h => by simp [partsFitF] at h
  | k, _ :: ts, .full _ rest, h => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := partsFit_length (k + 1) ts rest h.2
    simp only [Parts.length, List.length_cons]
    omega
  | k, _ :: ts, .vacant rest, h => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := partsFit_length (k + 1) ts rest h.2
    simp only [Parts.length, List.length_cons]
    omega

/-- A part of an aggregate at an existing place exists. -/
theorem child_exists {q : Place} {hp tag} {ps : Parts} {i : Nat} (pq : s.placeExists q = true)
    (hg : s.get? q = some (.owned (.agg hp tag ps))) (lt : i < ps.length) :
    s.placeExists (q.below [i]) = true := by
  have hg' : s.get? ⟨q.root, q.path⟩ = some (.owned (.agg hp tag ps)) := hg
  unfold Store.placeExists at pq ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at pq ⊢
  refine ⟨⟨pq.1.1, fun n hn => ?_⟩, ?_⟩
  · have hn' : n < q.path.length + 1 := by simpa [Place.below] using hn
    show s.holds ⟨q.root, (q.path ++ [i]).take n⟩ = true
    rcases Nat.lt_or_ge n q.path.length with h | h
    · rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      exact pq.1.2 n h
    · have e : n = q.path.length := by omega
      rw [e, List.take_left' rfl]
      simp [Store.holds, hg']
  · simp [Place.below, hg', lt]

/-- Under a map every key's entry exists, whether or not it holds a value. -/
theorem entry_exists {q : Place} {m : Sparse} (j : Nat) (pq : s.placeExists q = true)
    (hg : s.get? q = some (.owned (.keyed m))) : s.placeExists (q.below [j]) = true := by
  have hg' : s.get? ⟨q.root, q.path⟩ = some (.owned (.keyed m)) := hg
  unfold Store.placeExists at pq ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at pq ⊢
  refine ⟨⟨pq.1.1, fun n hn => ?_⟩, ?_⟩
  · have hn' : n < q.path.length + 1 := by simpa [Place.below] using hn
    show s.holds ⟨q.root, (q.path ++ [j]).take n⟩ = true
    rcases Nat.lt_or_ge n q.path.length with h | h
    · rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      exact pq.1.2 n h
    · have e : n = q.path.length := by omega
      rw [e, List.take_left' rfl]
      simp [Store.holds, hg']
  · simp [Place.below, hg']

/-- A field a fitting value has a type for is one of its parts. -/
theorem field_exists {q : Place} {t : Ty} {v : Owned} {L : List Place} {i : Nat}
    (pq : s.placeExists q = true) (fit : holdsFitExcept tc s t q L = true)
    (no : (exemptUnder q L).contains [] = false) (hg : s.get? q = some (.owned v))
    (el : tc.elem t = none) (part : (partTy tc t v i).isSome = true) :
    s.placeExists (q.below [i]) = true := by
  obtain ⟨v', hg', hf⟩ := holdsFit_get fit no
  rw [hg] at hg'
  cases hg'
  cases v with
  | int _ _ _ => simp [partTy] at part
  | float _ _ => simp [partTy] at part
  | unit => simp [partTy] at part
  | handle _ => simp [partTy] at part
  | keyed _ => simp [partTy] at part
  | agg heap tag parts =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at hf
    simp only [Bool.and_eq_true, el] at hf
    have body := hf.2
    obtain ⟨ft, hp⟩ := Option.isSome_iff_exists.mp part
    have hfs : ∃ fs, partsFitF (fitsF tc (Owned.agg heap tag parts).size) (exemptUnder q L) 0 fs parts = true ∧
        fs[i]? = some ft := by
      cases hv : tc.variants t with
      | nil =>
        simp only [hv] at body
        split at body
        · rename_i isSet
          simp [partTy, hv, List.isEmpty_iff.mp isSet.2] at hp
        · exact ⟨_, body, by simpa [partTy, hv] using hp⟩
      | cons f fs =>
        cases hh : (f :: fs)[tag]? with
        | none => simp [hv, hh] at body
        | some ts =>
          simp only [hv, hh, Bool.and_eq_true] at body
          exact ⟨ts, body.2, by simpa [partTy, hv, hh] using hp⟩
    obtain ⟨fs, hpf, hfi⟩ := hfs
    apply child_exists pq hg
    rw [partsFit_length 0 fs parts hpf]
    exact (List.getElem?_eq_some_iff.mp hfi).1

/-- A slot a fitting storage counts filled is one of its slots. -/
theorem slot_exists (law : LawfulCells tc) {q : Place} {t : Ty} {L : List Place} {j : Nat}
    (pq : s.placeExists q = true) (fit : holdsFitExcept tc s t q L = true)
    (no : (exemptUnder q L).contains [] = false) (base : RowEdit.storageAt tc s rt q = some t)
    (filled : slotFilled tc s rt (q.below [Layout.slots, j]) = true) :
    s.placeExists (q.below [Layout.slots, j]) = true := by
  obtain ⟨_, np, e, el⟩ := RowEdit.storage_facts base
  obtain ⟨v, hg, hf⟩ := holdsFit_get fit no
  simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at hf
  cases v with
  | int _ _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
  | float _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
  | unit => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
  | handle _ => have f : tc.handle t = true := hf; simp [f] at np
  | keyed _ => cases (show false = true from hf)
  | agg heap tag parts =>
    have joined : (q.below [Layout.slots]).below [j] = q.below [Layout.slots, j] := by
      rw [below_below]; rfl
    by_cases hkey : tc.keyed t = true
    · simp only [Bool.and_eq_true, el, hkey, ↓reduceIte] at hf
      obtain ⟨-, body⟩ := hf
      split at body
      · rename_i cap m
        have slots := child_exists (i := Layout.slots) pq hg (by simp [Parts.length, Layout.slots])
        have inner := entry_exists j slots
          (get_part hg (i := Layout.slots) (w := .keyed m) (by simp [Parts.get?, Layout.slots]))
        rwa [joined] at inner
      · contradiction
    have hkey' : tc.keyed t = false := Bool.eq_false_iff.mpr hkey
    simp only [Bool.and_eq_true, el, hkey', Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨_, hw, _⟩ := hf
    obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, hv⟩ := window_form hw
    cases hv
    rw [window_iff] at hw
    have mem : ((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
        ((tc.subscript t).slot head.toNat cap.toNat)).contains j = true := by
      have hs : RowEdit.storageAt tc s rt ⟨q.root, q.path⟩ = some t := base
      have hd : descriptor s ⟨q.root, q.path⟩ = some (len.toNat, head.toNat, cap.toNat) := by
        show descriptor s q = _
        simp [descriptor, wordAt, ov_get_path hg, Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap]
      unfold slotFilled at filled
      simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse] at filled
      simpa [hs, hd, hkey'] using filled
    obtain ⟨k, hk, hkj⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
    have jb : j < cap.toNat := by
      rw [← hkj]
      exact law.slot_lt t (by simp [el]) _ _ k (Nat.lt_of_lt_of_le (mem_offsets.mp hk).2 hw.1.2.1)
    have slots := child_exists (i := Layout.slots) pq hg
      (by simp only [Parts.length, Layout.slots]; omega)
    have inner := child_exists (i := j) slots
      (get_part hg (i := Layout.slots) (w := .agg sh st xs) (by simp [Parts.get?, Layout.slots]))
      (by rw [hw.1.1]; exact jb)
    rwa [joined] at inner

/-! ## One step -/

/-- A descriptor is read from a place that holds a value. -/
theorem desc_holds {q : Place} {x : Nat × Nat × Nat} (h : descriptor s q = some x) : s.holds q = true := by
  obtain ⟨n, hh, c⟩ := x
  have word := (ov_desc_words h).1
  apply holds_of_below (r := [Layout.len])
  unfold wordAt at word
  cases hg : s.get? (q.below [Layout.len]) with
  | none => simp [hg] at word
  | some _ => simp [Store.holds, hg]

variable [DecidableEq Ty]

/-- What a freshly written step within a value selects from one place: a field of the value
there, a descriptor word of it, the boundaries of the run of segments there,
or a slot of the storage there. -/
theorem child {q d : Place} {a : StepR Ty} {z : Sel}
    (parent : RowEdit.parentFits tc s rt (.one q) a = true)
    (shape : (Sel.one q).stepShaped tc val s a = true)
    (sel : selStep tc val s (.one q) a = some z) (member : d ∈ z.places) (part : ∀ t w, a ≠ .part t w)
    (inside : a ≠ .content) :
    (∃ i t v, d = q.below [i] ∧ RowEdit.addressTy tc s rt q = some t ∧ s.get? q = some (.owned v) ∧
        tc.elem t = none ∧ (partTy tc t v i).isSome = true ∧ (tc.primitive t || tc.handle t) = false) ∨
      (∃ ws t, (∃ i, a = .measure i) ∧ d = q.below ws ∧ RowEdit.addressTy tc s rt q = some t ∧
        (wordPath tc t ws = true ∨
          ∃ i, ws = [i] ∧ RowEdit.storageAt tc s rt q = some t ∧ tc.boundsPart t i = true)) ∨
      ∃ j t, d = q.below [Layout.slots, j] ∧ RowEdit.storageAt tc s rt q = some t ∧ s.holds q = true := by
  have slots {t : Ty} {h c : Nat} {offs : List Nat} {x : Nat × Nat × Nat}
      (base : RowEdit.storageAt tc s rt q = some t) (desc : descriptor s q = some x)
      (mem : d ∈ slotPlaces (tc.subscript t) q h c offs) :
      ∃ j t, d = q.below [Layout.slots, j] ∧ RowEdit.storageAt tc s rt q = some t ∧ s.holds q = true := by
    obtain ⟨k, _, e⟩ := List.mem_map.mp mem
    exact ⟨_, t, e.symm, base, desc_holds desc⟩
  cases a with
  | deref => simp [RowEdit.parentFits] at parent
  | part t w => exact (part t w rfl).elim
  | content => exact (inside rfl).elim
  | key j =>
    right; right
    obtain ⟨u, base, _⟩ := SlotFilled.keyed_base (by simpa only [RowEdit.parentFits] using parent) (.inl ⟨j, rfl⟩)
    simp only [selStep] at sel
    split at sel
    · rename_i hg
      obtain rfl := Option.some.inj sel
      exact ⟨_, u, List.mem_singleton.mp member, base, by simp [Store.holds, hg]⟩
    · contradiction
  | keys j =>
    right; right
    obtain ⟨u, base, _⟩ := SlotFilled.keyed_base (by simpa only [RowEdit.parentFits] using parent) (.inr ⟨j, rfl⟩)
    simp only [selStep] at sel
    split at sel
    · rename_i hg
      unfold entriesAt at sel
      cases hk : Prelude.KeySet.capturedKeys (val j) with
      | none => simp [hk] at sel
      | some keys =>
        simp only [hk] at sel
        by_cases nd : (keys.map q.entry).Nodup
        · simp only [nd, ↓reduceIte, Option.some.injEq] at sel
          subst sel
          obtain ⟨k, _, e⟩ := List.mem_map.mp member
          exact ⟨_, u, e.symm, base, by simp [Store.holds, hg]⟩
        · simp [nd] at sel
    · contradiction
  | field i | payload _ i =>
    left
    obtain rfl := Option.some.inj sel
    simp only [RowEdit.parentFits] at parent
    split at parent
    · rename_i t v ht hg
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at parent
      obtain ⟨⟨⟨⟨np, el⟩, ft⟩, pt⟩, _⟩ := parent
      simp only [fieldStepTyped, Bool.and_eq_true] at ft
      exact ⟨i, t, v, List.mem_singleton.mp member, ht, hg, el, by rw [pt]; exact ft.1.2,
        by simpa using np⟩
    · contradiction
  | measure i =>
    right; left
    obtain rfl := Option.some.inj sel
    obtain ⟨t, base, word⟩ := measure_word parent
    exact ⟨[i], t, ⟨i, rfl⟩, List.mem_singleton.mp member, base, word.imp_right fun h => ⟨i, rfl, h⟩⟩
  | index t j | range t lo hi | page t j | segAll t =>
    right; right
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
    cases desc : descriptor s q with
    | none => simp [selStep, desc] at sel
    | some x =>
      obtain ⟨n, h, c⟩ := x
      simp only [selStep, desc, Option.bind_some, Option.map_some, slotPlaces, List.map_cons, List.map_nil,
        List.head?_cons, Option.some.injEq] at sel
      subst z
      first
        | exact slots base desc member
        | exact ⟨_, t, List.mem_singleton.mp member, base, desc_holds desc⟩
  | segment t j =>
    right; right
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
    cases value : s.get? q with
    | none => simp [Sel.stepShaped, value] at shape
    | some v =>
      cases v with
      | owned w =>
        cases desc : descriptor s q with
        | none => simp [Sel.stepShaped, value, desc] at shape
        | some x =>
          obtain ⟨n, h, c⟩ := x
          cases extent : tc.segmentExtent t w (val j) with
          | none => simp [Sel.stepShaped, value, desc, extent] at shape
          | some pair =>
            obtain ⟨lo, hi⟩ := pair
            simp only [selStep, value, desc, extent, Option.map_some, Option.some.injEq] at sel
            subst z
            exact slots base desc member
      | _ => simp [Sel.stepShaped, value] at shape

omit [DecidableEq Ty] in
/-- A place that fits but under the holes `K`, or restarts there, fits but
under holes that leave it to be read. -/
theorem clear {F : Place → Prop} {K : List Place} (again : Restart tc s rt F K) {q : Place} {t : Ty}
    (r : F q) (pq : s.placeExists q = true) (held : s.holds q = true ∨ slotFilled tc s rt q = true)
    (ta : RowEdit.addressTy tc s rt q = some t) (fit : holdsFitExcept tc s t q K = true) :
    ∃ L, (∀ y ∈ L, y ∈ K) ∧ (exemptUnder q L).contains [] = false ∧ holdsFitExcept tc s t q L = true := by
  cases ex : (exemptUnder q K).contains [] with
  | false => exact ⟨K, fun _ h => h, ex, fit⟩
  | true => exact ⟨[], by simp, by simp [exemptUnder], again q t r pq held ta ex⟩

/-- A place of `F` a freshly written step selects exists and fits where the
place it steps from does. `F` holds of a place where it holds of one below it.
`R` is what the start knows of the places of `F`, which a restart there may
need. The value of a frozen object that a content step enters is good by
`content`. -/
theorem next (law : LawfulCells tc) {F : Place → Prop} (up : ∀ q p, F (q.below p) → F q) {R : Prop}
    {K : List Place} (content : ∀ o, F ⟨.frozen o, []⟩ → R ∧ Good tc s rt K ⟨.frozen o, []⟩)
    (again : R → Restart tc s rt F K)
    {q : Place} {a : StepR Ty} {z : Sel} (start : F q → R ∧ Good tc s rt K q)
    (parent : RowEdit.parentFits tc s rt (.one q) a = true)
    (bound : (Sel.one q).stepBound tc val s a = true)
    (shape : (Sel.one q).stepShaped tc val s a = true)
    (sel : selStep tc val s (.one q) a = some z) (part : ∀ t w, a ≠ .part t w) :
    ∀ d ∈ z.places, F d → R ∧ Good tc s rt K d := by
  intro d hd hr
  by_cases inside : a = .content
  · subst inside
    simp only [selStep] at sel
    split at sel
    · obtain rfl := Option.some.inj sel
      obtain rfl := List.mem_singleton.mp hd
      exact content _ hr
    · cases sel
  have filled := SlotFilled.single parent bound shape sel hd part
  rcases child parent shape sel hd part inside with ⟨i, t, v, rfl, ta, hg, el, pt, np⟩ | ⟨ws, t, _, rfl, ta, path⟩ |
    ⟨j, t, rfl, base, held⟩
  · have r : F q := up _ _ hr
    obtain ⟨known, good⟩ := start r
    refine ⟨known, ⟨fun u tu => ?_, fun word => ?_, .inr filled⟩⟩
    rotate_left
    · obtain ⟨u, tu⟩ := RowEdit.field_typed ta hg np el pt
      rw [RowEdit.wordPos_typed tu] at word
      cases word
    obtain ⟨pq, fit⟩ := good.part t ta
    obtain ⟨L, sub, no, fit'⟩ := clear (again known) r pq (.inl (by simp [Store.holds, hg])) ta fit
    have pd := field_exists pq fit' no hg el pt
    exact ⟨pd, holdsFit_mono sub (project law fit' ta tu (ov_covers_below _ _) (ancestors pd) (.inr filled))⟩
  · have r : F q := up _ _ hr
    obtain ⟨known, good⟩ := start r
    rcases path with path | ⟨i, rfl, storage, bounds⟩
    rotate_left
    · refine ⟨known, ⟨fun u tu => ?_, fun word => ?_, .inr filled⟩⟩
      · rw [RowEdit.bounds_untyped storage bounds] at tu
        cases tu
      · rw [RowEdit.bounds_no_word storage bounds] at word
        cases word
    refine ⟨known, ⟨fun u tu => ?_, fun _ => ?_, .inr filled⟩⟩
    · rw [RowEdit.word_untyped path ta] at tu
      cases tu
    · obtain ⟨pq, fit⟩ := good.part t ta
      obtain ⟨L, _, no, fit'⟩ := clear (again known) r pq good.occ ta fit
      obtain ⟨_, value, _⟩ := word_value law path fit' no
      exact ⟨below_there pq value, word_fit law path fit⟩
  · have r : F q := up _ _ hr
    obtain ⟨known, good⟩ := start r
    refine ⟨known, ⟨fun u tu => ?_, fun word => ?_, .inr filled⟩⟩
    rotate_left
    · obtain ⟨_, _, e, el⟩ := RowEdit.storage_facts base
      have tu := RowEdit.slot_types base el (es := [q.below [Layout.slots, j]])
        (fun x mem => ⟨j, List.mem_singleton.mp mem⟩) _ List.mem_cons_self
      rw [RowEdit.wordPos_typed tu] at word
      cases word
    have ta := (RowEdit.storage_facts base).1
    obtain ⟨pq, fit⟩ := good.part t ta
    obtain ⟨L, sub, no, fit'⟩ := clear (again known) r pq (.inl held) ta fit
    have pd := slot_exists law pq fit' no base filled
    exact ⟨pd, holdsFit_mono sub (project law fit' ta tu (ov_covers_below _ _) (ancestors pd) (.inr filled))⟩

/-- A failed selection stays failed. -/
theorem fold_none : ∀ ss : List (StepR Ty),
    ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) none = none
  | [] => rfl
  | _ :: ss => fold_none ss

omit [DecidableEq Ty] in
/-- The length of selected entries is good where it exists. -/
theorem Good.of_length (law : LawfulCells tc) {K : List Place} {q : Place}
    (len : RowEdit.lengthPlace tc s rt q = true) (there : s.placeExists q = true) : Good tc s rt K q := by
  obtain ⟨_, n, _, _, _, ⟨_, small⟩, value⟩ := lengthPlace_iff.mp len
  exact ⟨fun u ty => (nomatch (RowEdit.wordPos_untyped (lengthPlace_word len)).symm.trans ty),
    fun _ => ⟨there, holdsFit_mk (k := 1) value (number_fits law small _)⟩, .inl (by simp [Store.holds, value])⟩

/-- No step starts at the length of selected entries. -/
theorem length_last {q d : Place} {a : StepR Ty} {z : Sel} (len : RowEdit.lengthPlace tc s rt q = true)
    (parent : RowEdit.parentFits tc s rt (.one q) a = true) (shape : (Sel.one q).stepShaped tc val s a = true)
    (sel : selStep tc val s (.one q) a = some z) (member : d ∈ z.places) (part : ∀ t w, a ≠ .part t w) : False := by
  have untyped := RowEdit.wordPos_untyped (lengthPlace_word len)
  by_cases inside : a = .content
  · subst inside
    simp [RowEdit.parentFits, untyped] at parent
  rcases child parent shape sel member part inside with ⟨_, _, _, _, ta, _⟩ | ⟨_, _, _, _, ta, _⟩ | ⟨_, _, _, base, _⟩
  · cases untyped.symm.trans ta
  · cases untyped.symm.trans ta
  · cases untyped.symm.trans (RowEdit.storage_facts base).1

/-- What one freshly written step hands from a place to each place it selects
there, the steps of a written place hand from the places they start from to
those they select, or they end at the length of selected entries. That length
is below none of the entries, and there may be none. -/
theorem steps {G : Place → Prop}
    (one : ∀ {q : Place} {a : StepR Ty} {z : Sel}, RowEdit.parentFits tc s rt (.one q) a = true →
      (Sel.one q).stepBound tc val s a = true → (Sel.one q).stepShaped tc val s a = true →
      selStep tc val s (.one q) a = some z → (∀ t w, a ≠ .part t w) → G q → ∀ d ∈ z.places, G d) :
    ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
      (∀ t w, StepR.part t w ∉ ss) →
      (∀ d ∈ x.places, G d ∨ RowEdit.lengthPlace tc s rt d = true) →
      ∀ d ∈ z.places, G d ∨ RowEdit.lengthPlace tc s rt d = true
  | [], x, z, h, _, start => by
    obtain rfl := Option.some.inj h
    exact start
  | a :: ss, x, z, h, part, start => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      refine steps one ss y h (fun t w m => part t w (List.mem_cons_of_mem _ m)) ?_
      have no : ∀ t w, a ≠ .part t w := by
        rintro t w rfl
        exact part t w List.mem_cons_self
      unfold RowEdit.freshStep formationStep at hy
      split at hy
      · rename_i parent
        split at hy
        · rename_i check
          obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp check
          cases x with
          | one q =>
            intro d member
            exact .inl (one parent bound shape hy no ((start q (List.mem_singleton_self q)).resolve_right
              fun len => length_last len parent shape hy member no) d member)
          | elems b es =>
            intro d member
            by_cases measure : ∃ i, a = .measure i
            · obtain ⟨i, rfl⟩ := measure
              simp only [selStep] at hy
              split at hy
              · obtain rfl := Option.some.inj hy
                rw [List.mem_singleton.mp member]
                exact .inr (measure_length parent)
              · cases hy
            refine start d ?_
            cases a <;> simp only [RowEdit.parentFits, selStep] at parent hy <;> try contradiction
            case index t j =>
              obtain ⟨w, get, eq⟩ := Option.map_eq_some_iff.mp hy
              subst y
              rw [List.mem_singleton.mp member]
              exact List.mem_of_getElem? get
            case range t lo hi =>
              split at hy
              · cases hy
              obtain rfl := Option.some.inj hy
              obtain ⟨_, _, _, get⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) d member
              exact List.mem_of_getElem? get
            case measure i => exact (measure ⟨i, rfl⟩).elim
        · contradiction
      · contradiction

/-- The steps of a written place keep what holds of each selected place of
`F`, or end at the length of selected entries. -/
theorem walk (law : LawfulCells tc) {F : Place → Prop} (up : ∀ q p, F (q.below p) → F q) {R : Prop}
    {K : List Place} (content : ∀ o, F ⟨.frozen o, []⟩ → R ∧ Good tc s rt K ⟨.frozen o, []⟩)
    (again : R → Restart tc s rt F K) (ss : List (StepR Ty)) (x : Sel) {z : Sel}
    (h : ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z)
    (part : ∀ t w, StepR.part t w ∉ ss) (start : ∀ d ∈ x.places, F d → R ∧ Good tc s rt K d) :
    ∀ d ∈ z.places, F d → (R ∧ Good tc s rt K d) ∨ RowEdit.lengthPlace tc s rt d = true :=
  fun d hd hr => (steps (G := fun d => F d → R ∧ Good tc s rt K d)
    (fun parent bound shape sel no start => next law up content again start parent bound shape sel no) ss x h part
    (fun d hd => .inl (start d hd)) d hd).imp_left (· hr)

/-- A place that freshly written steps select has an address type where the
places above it that they start from do. No step of them names a measure,
whose word has none, and the place is in no frozen value. -/
theorem addressed {d : Place} (nf : d.root.isFrozen = false) :
    ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
      (∀ t w, StepR.part t w ∉ ss) → (∀ i, StepR.measure i ∉ ss) →
      (∀ q ∈ x.places, q.covers d = true → ∃ u, RowEdit.addressTy tc s rt q = some u) →
      ∀ q ∈ z.places, q.covers d = true → ∃ u, RowEdit.addressTy tc s rt q = some u
  | [], x, z, h, _, _, start => by
    obtain rfl := Option.some.inj h
    exact start
  | a :: ss, x, z, h, part, word, start => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      refine addressed nf ss y h (fun t w m => part t w (List.mem_cons_of_mem _ m))
        (fun i m => word i (List.mem_cons_of_mem _ m)) ?_
      have no : ∀ t w, a ≠ .part t w := by
        rintro t w rfl
        exact part t w List.mem_cons_self
      have kept : ∀ i, a ≠ .measure i := by
        rintro i rfl
        exact word i List.mem_cons_self
      unfold RowEdit.freshStep formationStep at hy
      split at hy
      · rename_i parent
        split at hy
        · rename_i check
          obtain ⟨-, shape⟩ := Bool.and_eq_true_iff.mp check
          intro e member under
          cases x with
          | one q =>
            by_cases inside : a = .content
            · subst inside
              simp only [selStep] at hy
              split at hy
              · obtain rfl := Option.some.inj hy
                obtain rfl := List.mem_singleton.mp member
                rw [(ov_covers_iff.mp under).1] at nf
                cases nf
              · cases hy
            rcases child parent shape hy member no inside with ⟨i, t, v, rfl, ta, hg, el, pt, np⟩ |
              ⟨_, _, ⟨i, eq⟩, _⟩ | ⟨j, t, rfl, base, _⟩
            · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp pt
              exact ⟨u, addressTy_below ta (by simp [RowEdit.route, np, el, hg, hu])⟩
            · exact (kept i eq).elim
            · obtain ⟨ta, np, u, el⟩ := RowEdit.storage_facts base
              exact ⟨u, addressTy_below ta (RowHeldFit.route_slot np el)⟩
          | elems b es =>
            refine start e ?_ under
            cases a <;> simp only [RowEdit.parentFits, selStep] at parent hy <;> try contradiction
            case index t j =>
              obtain ⟨w, get, eq⟩ := Option.map_eq_some_iff.mp hy
              subst y
              rw [List.mem_singleton.mp member]
              exact List.mem_of_getElem? get
            case range t lo hi =>
              split at hy
              · cases hy
              obtain rfl := Option.some.inj hy
              obtain ⟨_, _, _, get⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) e member
              exact List.mem_of_getElem? get
            case measure i => exact (kept i rfl).elim
        · contradiction
      · contradiction

end Kernel.FormedFit
