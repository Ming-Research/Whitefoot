import Whitefoot.EventReads
import Whitefoot.OwnProofs.EventPlaces
import Whitefoot.OwnProofs.PartBoundaries

/-!
# Which reference variables hold a run (#1925)

`ReferencesKinded` follows from the check of the program's table
(`referencesFormed`). A row gives a reference variable a selection where one
of its events forms it, and the steps the source writes say whether that is a
run and whether its elements are a map's selected entries (`place_run`); a
bare referent, an atomic statement's binding and an argument take over what
the table already says.

The number of elements is a word at each boundary, though the run may be gone
by the time the row has ended: `RangesCounted` gives it as the row starts, a
formation counts from the words of a storage that fits there
(`FormedFit.Good`), and a map's selected entries are as many as the keys of a
key set (`formed_ok`).
-/

namespace Kernel.ReferenceKinds

open EventCut (EventJudged)

section Selections
variable {Ty : Type}

/-! ## What the last step says -/

/-- A step other than a referent's selects a run exactly where it says so. -/
theorem step_run {tc : TypeCells Ty} {val : Valuation} {s : Store} {z y : Sel} {a : StepR Ty} (no : a ≠ .deref)
    (h : selStep tc val s z a = some y) : y.run? = a.run? := by
  cases z with
  | one q =>
    cases a with
    | deref => exact (no rfl).elim
    | content =>
      obtain ⟨_, rfl⟩ := RowOperands.selStep_enters h
      rfl
    | field i | payload _ i | measure i =>
      obtain rfl := Option.some.inj h
      rfl
    | key i =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        rfl
      · cases h
    | keys i =>
      simp only [selStep] at h
      split at h
      · unfold entriesAt at h
        split at h
        · cases h
        · dsimp only at h
          split at h
          · obtain rfl := Option.some.inj h
            rfl
          · cases h
      · cases h
    | index t i =>
      simp only [selStep] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    | range t lo hi | page t k | segAll t | part t w =>
      simp only [selStep] at h
      obtain ⟨⟨_, _, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    | segment t i =>
      simp only [selStep] at h
      split at h
      · obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · cases h
  | elems b es =>
    cases a with
    | deref => exact (no rfl).elim
    | index t i =>
      simp only [selStep] at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · rename_i plain
        obtain rfl := Option.some.inj h
        exact congrArg some (Bool.eq_false_iff.mpr plain)
    | measure i =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        rfl
      · cases h
    | _ => simp [selStep] at h

/-- A place whose last step is no referent selects a run exactly where that
step says so. -/
theorem placeRun_last {runs : String → Option Bool} {p : RPlace Ty} {a : StepR Ty} (last : p.steps.getLast? = some a)
    (no : a ≠ .deref) : placeRun runs p = a.run? := by
  unfold placeRun
  rw [last]
  cases a <;> first | rfl | exact (no rfl).elim

/-- What a written place selects is a run exactly where the table says so of
the place, where the reference variable it goes through holds one exactly where
the table says so. -/
theorem place_run {tc : TypeCells Ty} {val : Valuation} {s : Store} {f : Sel → StepR Ty → Option Sel}
    (sub : ∀ z a y, f z a = some y → selStep tc val s z a = some y) {c : Ctx Ty} {p : RPlace Ty} {x z : Sel}
    {runs : String → Option Bool} (fold : (writtenSteps c p).2.foldl (fun o a => o.bind fun y => f y a) (some x) = some z)
    (direct : .deref ∉ (writtenSteps c p).2) (held : ∀ r, holderOf c p = some r → x.run? = runs r)
    (own : holderOf c p = none → x.run? = none) : z.run? = placeRun runs p := by
  rcases List.eq_nil_or_concat (writtenSteps c p).2 with nil | ⟨ss, a, eq⟩
  · rw [nil] at fold
    obtain rfl := Option.some.inj fold
    cases through : holderOf c p with
    | none =>
      rw [PlaceReads.written_none through] at nil
      have nil : p.steps = [] := nil
      rw [own through]
      simp [placeRun, nil]
    | some r =>
      obtain ⟨_, root, rest, steps⟩ := RowOperands.holder_some through
      simp only [writtenSteps, through, steps] at nil
      subst nil
      rw [held r through]
      simp [placeRun, steps, root]
  · rw [List.concat_eq_append] at eq
    rw [eq, List.foldl_append] at fold
    obtain ⟨y, _, step⟩ := Option.bind_eq_some_iff.mp fold
    have no : a ≠ .deref := by
      rintro rfl
      exact direct (by rw [eq]; simp)
    rw [step_run no (sub _ _ _ step)]
    refine (placeRun_last ?_ no).symm
    cases through : holderOf c p with
    | none =>
      rw [PlaceReads.written_none through] at eq
      have eq : p.steps = ss ++ [a] := eq
      rw [eq, List.getLast?_append]
      rfl
    | some r =>
      obtain ⟨_, _, rest, steps⟩ := RowOperands.holder_some through
      simp only [writtenSteps, through, steps] at eq
      rw [steps, eq, ← List.cons_append, List.getLast?_append]
      rfl

/-- The table's check of an event is of the place it forms for each reference
variable it binds. -/
theorem formed_table {prog : OwnProgram Ty} {runs : Nat → String → Option Bool} {fn : Nat} {e : Ev Ty} {c : Ctx Ty}
    {x : String} {p : RPlace Ty} (ok : e.referencesFormed prog runs fn = true) (place : e.formedPlace c x = some p) :
    placeRun (runs fn) p = runs fn x := by
  cases e with
  | formRef r q =>
    simp only [Ev.formedPlace] at place
    split at place
    · rename_i same
      obtain rfl := Option.some.inj place
      obtain rfl : r = x := by simpa using same
      simpa [Ev.referencesFormed] using ok
    · cases place
  | formEntries r m keys i =>
    simp only [Ev.formedPlace] at place
    split at place
    · rename_i same
      obtain rfl := Option.some.inj place
      obtain rfl : r = x := by simpa using same
      have ok : runs fn r = some true := by simpa [Ev.referencesFormed] using ok
      rw [ok]
      exact placeRun_last (a := .keys i) (by simp [RPlace.extend]) (by simp)
    · cases place
  | formRange r b lo hi =>
    simp only [Ev.formedPlace] at place
    split at place
    · rename_i same
      obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp place
      obtain rfl : r = x := by simpa using same
      have ok : runs fn r = some false := by simpa [Ev.referencesFormed] using ok
      rw [ok]
      exact placeRun_last (a := .range t lo hi) (by simp [RPlace.extend]) (by simp)
    · cases place
  | selectRef q v bs =>
    simp only [Ev.formedPlace] at place
    obtain ⟨⟨y, i⟩, found, rfl⟩ := Option.map_eq_some_iff.mp place
    obtain rfl : y = x := by simpa using List.find?_some found
    have ok := List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)
    have ok : runs fn y = none := by simpa using ok
    rw [ok]
    exact placeRun_last (a := .payload v i) (by simp [RPlace.extend]) (by simp)
  | _ => simp [Ev.formedPlace] at place

/-! ## How many elements a run has -/

/-- The number of a run's elements is a word. -/
def Small : Sel → Prop
  | .one _ => True
  | .elems _ es => es.length < 2 ^ 64

/-- A key set has fewer keys than a word counts [PRE-1]. -/
theorem keys_small {v : Owned} {ks : Prelude.KeySet} (h : Prelude.KeySet.ofOwned v = some ks) :
    ks.keys.length < 2 ^ 64 := by
  have valid : ks.valid = true := by
    unfold Prelude.KeySet.ofOwned at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      rw [← Bool.not_eq_false]
      intro no
      rw [no] at ok
      simp [guard] at ok
    · cases h
  simp only [Prelude.KeySet.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.2.2.1

/-- A selection of the entries of as many keys as a key set has. -/
theorem entries_small {q : Place} {ks : Prelude.KeySet} {v : Owned} {z : Sel}
    (h : Prelude.KeySet.ofOwned v = some ks) (sel : entriesAt q ks.capture = some z) : Small z := by
  unfold entriesAt at sel
  rw [Prelude.KeySet.capturedKeys_capture] at sel
  dsimp only at sel
  split at sel
  · obtain rfl := Option.some.inj sel
    simpa [Small] using keys_small h
  · cases sel

/-- What fits a word's type is a number a word holds. -/
theorem word_int {tc : TypeCells Ty} (law : LawfulCells tc) {w : Owned} (fit : fitsF tc 1 tc.word w [] = true) :
    ∃ n : Int, w = .int 64 false n ∧ n.toNat < 2 ^ 64 := by
  have prim : tc.primitive tc.word = true := law.word_primitive
  have plain : tc.handle tc.word = false := (law.2.2.2.2.2.1 _ prim).1
  have scalar : tc.scalar tc.word w = true := by
    simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at fit
    cases w with
    | int _ _ _ | float _ _ | unit => exact (Bool.and_eq_true_iff.mp fit).2
    | handle _ => exact absurd (show tc.handle tc.word = true from fit) (by simp [plain])
    | keyed _ => cases (show false = true from fit)
    | agg _ _ _ => simp [prim] at fit
  rw [law.word_scalar] at scalar
  obtain ⟨n, rfl, range⟩ := Owned.isInt_iff.mp scalar
  refine ⟨n, rfl, ?_⟩
  simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at range
  omega

/-- The length and the capacity of a storage that fits are words. -/
theorem desc_small {tc : TypeCells Ty} {rt : Root → Option Ty} (law : LawfulCells tc) {s : Store} {q : Place} {t : Ty}
    {L : List Place} (fit : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false)
    (base : RowEdit.storageAt tc s rt q = some t) {n h c : Nat} (desc : descriptor s q = some (n, h, c)) :
    n < 2 ^ 64 ∧ c < 2 ^ 64 := by
  obtain ⟨_, np, e, el⟩ := RowEdit.storage_facts base
  obtain ⟨len, cap⟩ := ov_desc_words desc
  cases keyed : tc.keyed t with
  | true =>
    exfalso
    obtain ⟨v, hg, hf⟩ := holdsFit_get fit no
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at hf
    cases v with
    | int _ _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | float _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | unit => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | handle _ => have f : tc.handle t = true := hf; simp [f] at np
    | keyed _ => cases (show false = true from hf)
    | agg heap tag parts =>
      simp only [Bool.and_eq_true, el, keyed, ↓reduceIte] at hf
      obtain ⟨_, body⟩ := hf
      split at body
      · simp [wordAt, ov_get_path hg, Owned.at?, Parts.get?, Layout.len] at len
      · contradiction
  | false =>
    have word : ∀ {i m : Nat}, i < Layout.slots → wordAt s q i = some m → m < 2 ^ 64 := by
      intro i m lt at_
      obtain ⟨w, get, fits⟩ := RowHeldFit.word_value law (ws := [i]) (by simp [wordPath, np, keyed, el, lt]) fit no
      obtain ⟨k, rfl, small⟩ := word_int law (fits [])
      simp only [wordAt, get, Option.some.injEq] at at_
      omega
    exact ⟨word (by decide) len, word (by decide) cap⟩

variable [DecidableEq Ty]

/-- A freshly written step other than a selection by keys selects as many
elements as a word counts, where the words of the storage it steps from are
words. -/
theorem step_small {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty} {z y : Sel} {a : StepR Ty}
    (words : ∀ q t n h c, z = .one q → RowEdit.storageAt tc s rt q = some t → descriptor s q = some (n, h, c) →
      n < 2 ^ 64 ∧ c < 2 ^ 64)
    (part : ∀ t w, a ≠ .part t w) (keys : ∀ k, a ≠ .keys k) (small : Small z)
    (h : RowEdit.freshStep tc val s rt z a = some y) : Small y := by
  unfold RowEdit.freshStep formationStep at h
  split at h
  rotate_left
  · cases h
  rename_i parent
  split at h
  rotate_left
  · cases h
  rename_i check
  obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp check
  cases z with
  | one q =>
    cases a with
    | deref => simp [RowEdit.parentFits] at parent
    | keys k => exact (keys k rfl).elim
    | part t w => exact (part t w rfl).elim
    | content =>
      obtain ⟨_, rfl⟩ := RowOperands.selStep_enters h
      trivial
    | field i | payload _ i | measure i =>
      obtain rfl := Option.some.inj h
      trivial
    | key i =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        trivial
      · cases h
    | index t i =>
      simp only [selStep] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
    | range t lo hi =>
      have base : RowEdit.storageAt tc s rt q = some t := by
        simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
      simp only [selStep] at h
      obtain ⟨⟨n, hh, c⟩, desc, rfl⟩ := Option.map_eq_some_iff.mp h
      have le := (words q t n hh c rfl base desc).1
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words desc).1, Option.any_some, decide_eq_true_eq] at bound
      simp only [Small, slotPlaces, offsets, List.length_map, List.length_range]
      omega
    | page t k =>
      have base : RowEdit.storageAt tc s rt q = some t := by
        simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
      simp only [selStep] at h
      obtain ⟨⟨n, hh, c⟩, desc, rfl⟩ := Option.map_eq_some_iff.mp h
      have le := (words q t n hh c rfl base desc).1
      simp only [Small, slotPlaces, offsets, List.length_map, List.length_range]
      have := Nat.min_le_right ((val k + 1) * tc.pageSize t) n
      omega
    | segAll t =>
      have base : RowEdit.storageAt tc s rt q = some t := by
        simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
      simp only [selStep] at h
      obtain ⟨⟨n, hh, c⟩, desc, rfl⟩ := Option.map_eq_some_iff.mp h
      have le := (words q t n hh c rfl base desc).2
      simp only [Small, slotPlaces, offsets, List.length_map, List.length_range]
      omega
    | segment t i =>
      have base : RowEdit.storageAt tc s rt q = some t := by
        simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using parent
      simp only [selStep] at h
      split at h
      · rename_i v n hh c value desc
        obtain ⟨⟨lo, hi⟩, extent, rfl⟩ := Option.map_eq_some_iff.mp h
        have le := (words q t _ _ _ rfl base desc).2
        simp only [Sel.stepShaped, value, desc, extent, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at shape
        simp only [Small, slotPlaces, offsets, List.length_map, List.length_range]
        omega
      · cases h
  | elems b es =>
    cases a with
    | deref => simp [RowEdit.parentFits] at parent
    | index t i =>
      simp only [selStep] at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · obtain rfl := Option.some.inj h
        have small : es.length < 2 ^ 64 := small
        simp only [Small, List.length_take, List.length_drop]
        omega
    | measure i =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        trivial
      · cases h
    | _ => simp [selStep] at h

/-- The steps of a written place, none of them a selection by keys, select as
many elements as a word counts, where each place they step from has a storage of
words (`G`). -/
theorem fold_small {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty} {G : Place → Prop}
    (one : ∀ {q : Place} {a : StepR Ty} {z : Sel}, RowEdit.parentFits tc s rt (.one q) a = true →
      (Sel.one q).stepBound tc val s a = true → (Sel.one q).stepShaped tc val s a = true →
      selStep tc val s (.one q) a = some z → (∀ t w, a ≠ .part t w) → G q → ∀ d ∈ z.places, G d)
    (words : ∀ {q : Place} {t : Ty} {n h c : Nat}, G q → RowEdit.storageAt tc s rt q = some t →
      descriptor s q = some (n, h, c) → n < 2 ^ 64 ∧ c < 2 ^ 64) :
    ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
      (∀ t w, StepR.part t w ∉ ss) → (∀ k, StepR.keys k ∉ ss) →
      (∀ d ∈ x.places, G d ∨ RowEdit.lengthPlace tc s rt d = true) → Small x → Small z
  | [], x, z, h, _, _, _, small => by
    obtain rfl := Option.some.inj h
    exact small
  | a :: ss, x, z, h, part, keys, start, small => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, FormedFit.fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      have next := FormedFit.steps one [a] x (z := y) (by simpa using hy)
        (fun t w mem => part t w (by rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)) start
      refine fold_small one words ss y h (fun t w m => part t w (List.mem_cons_of_mem _ m))
        (fun k m => keys k (List.mem_cons_of_mem _ m)) next (step_small ?_ ?_ ?_ small hy)
      · rintro q t n hh c rfl base desc
        rcases start q (List.mem_singleton_self q) with good | len
        · exact words good base desc
        · cases (RowEdit.wordPos_untyped (lengthPlace_word len)).symm.trans (RowEdit.storage_facts base).1
      · rintro t w rfl
        exact part t w List.mem_cons_self
      · rintro k rfl
        exact keys k List.mem_cons_self

end Selections

section Rows
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## A row -/

/-- The storage words of a grounded place are words. -/
theorem grounded_words (d : RowContext C P Ty) {s : Store} {q : Place} {t : Ty} {n h c : Nat}
    (start : RowFormedStep.Grounded d s q) (base : RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) q = some t)
    (desc : descriptor s q = some (n, h, c)) : n < 2 ^ 64 ∧ c < 2 ^ 64 := by
  have ta := (RowEdit.storage_facts base).1
  obtain ⟨K, _, again, good, _⟩ := start (RowHeldFit.root_typed ta)
  obtain ⟨there, fit⟩ := good.part t ta
  obtain ⟨L, _, no, fit⟩ := FormedFit.clear again rfl there good.occ ta fit
  exact desc_small (RowEditAccess.lawful d) fit no base desc

/-- A place a formation steps from is of a frozen value, or grounded. -/
private def Based (d : RowContext C P Ty) (s : Store) (q : Place) : Prop :=
  q.root.isFrozen = true ∨ RowFormedStep.Grounded d s q

/-- A step from such a place selects such places, at types that agree with the
declared ones outside the frozen values. -/
private theorem based_step {d : RowContext C P Ty} {s : Store} {rt : Root → Option Ty}
    (agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames s r) {q : Place} {a : StepR Ty} {z : Sel}
    (parent : RowEdit.parentFits d.R.tc s rt (.one q) a = true)
    (bound : (Sel.one q).stepBound d.R.tc (d.R.val d.m d.f) s a = true)
    (shape : (Sel.one q).stepShaped d.R.tc (d.R.val d.m d.f) s a = true)
    (sel : selStep d.R.tc (d.R.val d.m d.f) s (.one q) a = some z) (part : ∀ t w, a ≠ .part t w)
    (start : Based d s q) : ∀ y ∈ z.places, Based d s y := by
  intro y hy
  by_cases inside : a = .content
  · subst inside
    simp only [selStep] at sel
    split at sel
    · obtain rfl := Option.some.inj sel
      obtain rfl := List.mem_singleton.mp hy
      exact .inl rfl
    · cases sel
  have root : y.root = q.root := by
    rcases FormedFit.child parent shape sel hy part inside with
      ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  cases nf : q.root.isFrozen with
  | true => exact .inl (by rw [root]; exact nf)
  | false =>
    refine .inr (RowFormedStep.Grounded.step ?_ bound shape sel part
      (start.resolve_left (by rw [nf]; exact Bool.false_ne_true)) y hy)
    rw [← parent]
    exact (RowEdit.parentFits_root (z := .one q) (a := a) (agree q.root nf)).symm

/-- The storage words of such a place are words: the value of a frozen object
fits the type its handles name (`RowContext.contents`). -/
private theorem based_words {d : RowContext C P Ty} {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) (roots : RootsExist s) {p : RPlace Ty} {q : Place} {t : Ty} {n h c : Nat}
    (start : Based d s q) (base : RowEdit.storageAt d.R.tc s (d.typesIn s (d.captures pre) p) q = some t)
    (desc : descriptor s q = some (n, h, c)) : n < 2 ^ 64 ∧ c < 2 ^ 64 := by
  cases nf : q.root.isFrozen with
  | false =>
    exact grounded_words d (start.resolve_left (by rw [nf]; exact Bool.false_ne_true))
      ((RowEdit.storage_root (d.typesIn_of nf)).symm.trans base) desc
  | true =>
    have law := RowEditAccess.lawful d
    obtain ⟨o, root⟩ : ∃ o, q.root = .frozen o := by
      cases hr : q.root <;> simp [hr, Root.isFrozen] at nf
      exact ⟨_, rfl⟩
    have ta := (RowEdit.storage_facts base).1
    obtain ⟨T, hT⟩ := RowHeldFit.root_typed ta
    rw [root] at hT
    obtain ⟨_, path, _⟩ := cut.2.2
    obtain ⟨w, value, fit⟩ := d.contents path _ o T hT
    have held := FormedFit.desc_holds desc
    obtain ⟨v, get⟩ : ∃ v, s.get? q = some (.owned v) := by
      obtain ⟨r, l⟩ := q
      obtain rfl : r = .frozen o := root
      cases l with
      | nil => exact ⟨w, value⟩
      | cons i l =>
        simp only [Store.holds, Store.get?, value, Option.isSome_map] at held
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp held
        exact ⟨u, by simp [Store.get?, value, hu]⟩
    have good := FormedFit.Good.within law hT value fit root (RowFormedStep.value_exists roots get) held
    exact desc_small law (good.part t ta).2 (by simp [exemptUnder]) base desc

/-- Each declared reference variable holds in a store of a row a run exactly
where the table says so, of as many elements as a word counts. -/
def Kinds (d : RowContext C P Ty) (runs : Nat → String → Option Bool) (u : Store) : Prop :=
  ∀ (x : String) (t : Ty), d.b.decl? x = some (t, .ref) → ∀ (h : Held) (sel : Sel),
    u.root? (.binding d.f.act x) = some h → h.sel? = some sel → sel.run? = runs d.fn x ∧ Small sel

/-- The check of the table, at the events of a row's node. -/
def Checked (d : RowContext C P Ty) (runs : Nat → String → Option Bool) : Prop :=
  ∀ e ∈ d.whole.evs, e.referencesFormed d.R.prog runs d.fn = true

omit [DecidableEq Ty] in
/-- What an event forms for a reference variable: a place it names, or one more
step below it. -/
theorem formed_base {c : Ctx Ty} {e : Ev Ty} {x : String} {p : RPlace Ty} (place : e.formedPlace c x = some p) :
    ∃ q ∈ e.places, p.root = q.root ∧ (p.steps = q.steps ∨ ∃ a, p.steps = q.steps ++ [a] ∧
      ∀ k, a = .keys k → ∃ y keys, e = .formEntries y q keys k) := by
  cases e with
  | formRef r q =>
    simp only [Ev.formedPlace] at place
    split at place
    · obtain rfl := Option.some.inj place
      exact ⟨q, by simp [Ev.places], rfl, .inl rfl⟩
    · cases place
  | formEntries r m keys i =>
    simp only [Ev.formedPlace] at place
    split at place
    · obtain rfl := Option.some.inj place
      refine ⟨m, by simp [Ev.places], rfl, .inr ⟨.keys i, rfl, ?_⟩⟩
      rintro k eq
      cases eq
      exact ⟨r, keys, rfl⟩
    · cases place
  | formRange r b lo hi =>
    simp only [Ev.formedPlace] at place
    split at place
    · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp place
      exact ⟨b, by simp [Ev.places], rfl, .inr ⟨.range t lo hi, rfl, fun k eq => by cases eq⟩⟩
    · cases place
  | selectRef q v bs =>
    simp only [Ev.formedPlace] at place
    obtain ⟨⟨y, i⟩, _, rfl⟩ := Option.map_eq_some_iff.mp place
    exact ⟨q, by simp [Ev.places], rfl, .inr ⟨.payload v i, rfl, fun k eq => by cases eq⟩⟩
  | _ => simp [Ev.formedPlace] at place

/-- What a formation of a row gives the variable it binds is as the table
says, where the reference variables held so at the boundary before it. -/
theorem formed_ok (d : RowContext C P Ty) (last : EndShaped d)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : Nat → String → Option Bool}
    (checked : Checked d runs) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (before : Kinds d runs s) {name : String}
    (bound : name ∈ e.boundRefs) {p : RPlace Ty} {sel : Sel} {reads : List (Nat × Place)}
    (place : e.formedPlace d.context name = some p)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name =
      some (s, sel, reads))
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (boundSoFar d.f.act prior) p = some sel) : sel.run? = runs d.fn name ∧ Small sel := by
  have keys := EntryKeys.entryKeySetsHeld d
  have B := RowBoundary.boundary_sound d keys last _ pre s prior rfl cut
  have F := RowFormedStep.before_of d split cut bound B.shaped
  have J := EventJudged.of_node d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.1 d.reached.1.2.2.2.1
    d.reached.1.2.2.2.2.2.2.2.2.1 named d.body d.atWhole (Realized.ins_of_stateAt d.body d.state)
    (d.whole_split split)
  obtain ⟨ss, x, part, fold, origin, rfl, grounded⟩ :=
    RowFormedStep.selected_start d split cut F (B.fits keys split cut) (B.occupied cut) bound place fresh
  have direct : .deref ∉ (writtenSteps d.context p).2 := RowOperands.fresh_noDeref fresh
  obtain ⟨q, mem, root, steps⟩ := formed_base place
  have start : (∀ r, holderOf d.context p = some r → x.run? = runs d.fn r) ∧
      (holderOf d.context p = none → x.run? = none) ∧ Small x := by
    rcases origin with ⟨n, param, _⟩ | ⟨n, own, plain, rfl⟩ | ⟨k, const, rfl⟩ | ⟨g, _, _, through, hx⟩
    · exfalso
      rcases (J.named q mem).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [root, hw] at param <;> cases param
    · refine ⟨fun r through => ?_, fun _ => rfl, trivial⟩
      obtain ⟨_, _, _, steps⟩ := RowOperands.holder_some through
      exact absurd (by rw [steps]; exact List.mem_cons_self) plain
    · refine ⟨fun r through => ?_, fun _ => rfl, trivial⟩
      rw [(RowOperands.holder_some through).2.1] at const
      cases const
    · obtain ⟨t, decl⟩ := RowOperands.isRef_decl (RowOperands.holder_some through).1
      obtain ⟨h, root, sel⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨run, small⟩ := before g.name t decl h x root sel
      refine ⟨fun r through' => ?_, fun no => ?_, small⟩
      · rw [run, Option.some.inj (through.symm.trans through')]
      · rw [through] at no
        cases no
  refine ⟨?_, ?_⟩
  · rw [← formed_table (checked e (d.mem_whole (by simp [split]))) place]
    exact place_run (fun z a y h => by
      unfold RowEdit.freshStep at h
      split at h
      · exact RowOperands.formation_sel h
      · cases h) fold direct start.1 start.2.1
  · by_cases some_ : ∃ k, .keys k ∈ (writtenSteps d.context p).2
    · obtain ⟨k, inside⟩ := some_
      have written := PlaceReads.written_sub inside
      have clean := EventCut.no_keys (J.direct q mem) k
      rcases steps with same | ⟨a, same, why⟩
      · rw [same] at written
        exact absurd written clean
      rw [same] at written
      rcases List.mem_append.mp written with old | new
      · exact absurd old clean
      obtain rfl : StepR.keys k = a := List.mem_singleton.mp new
      obtain ⟨y, ks, rfl⟩ := why k rfl
      obtain ⟨ss, eq⟩ : ∃ ss, (writtenSteps d.context p).2 = ss ++ [.keys k] := by
        rcases List.eq_nil_or_concat (writtenSteps d.context p).2 with nil | ⟨ss, b, eq⟩
        · rw [nil] at inside
          cases inside
        · rw [List.concat_eq_append] at eq
          have last : p.steps.getLast? = some b := by
            cases through : holderOf d.context p with
            | none =>
              rw [PlaceReads.written_none through] at eq
              have eq : p.steps = ss ++ [b] := eq
              rw [eq, List.getLast?_append]
              rfl
            | some r =>
              obtain ⟨_, _, rest, steps⟩ := RowOperands.holder_some through
              simp only [writtenSteps, through, steps] at eq
              rw [steps, eq, ← List.cons_append, List.getLast?_append]
              rfl
          rw [same, List.getLast?_append] at last
          have here : StepR.keys k = b := Option.some.inj last
          exact ⟨ss, by rw [eq, here]⟩
      rw [eq, List.foldl_append] at fold
      obtain ⟨z, _, step⟩ := Option.bind_eq_some_iff.mp fold
      have step : selStep d.R.tc (d.R.val d.m d.f) s z (.keys k) = some sel := by
        unfold RowEdit.freshStep at step
        split at step
        · exact RowOperands.formation_sel step
        · cases step
      unfold captureSelection at capture
      obtain ⟨now, here, capture⟩ := Option.bind_eq_some_iff.mp capture
      obtain rfl := Option.some.inj here
      obtain ⟨_, _, capture⟩ := Option.bind_eq_some_iff.mp capture
      obtain ⟨_, _, capture⟩ := Option.bind_eq_some_iff.mp capture
      obtain ⟨_, checks, _⟩ := Option.bind_eq_some_iff.mp capture
      unfold formationReads at checks
      obtain ⟨_, _, checks⟩ := Option.bind_eq_some_iff.mp checks
      obtain ⟨from_, _, checks⟩ := Option.bind_eq_some_iff.mp checks
      cases from_ with
      | elems => cases checks
      | one z₀ =>
      obtain ⟨value, _, checks⟩ := Option.bind_eq_some_iff.mp checks
      cases value with
      | ref => cases checks
      | range => cases checks
      | owned v =>
      obtain ⟨set, holds, checks⟩ := Option.bind_eq_some_iff.mp checks
      obtain ⟨_, same, _⟩ := Option.bind_eq_some_iff.mp checks
      have same : d.R.val d.m d.f k = set.capture := by
        cases test : d.R.val d.m d.f k == set.capture with
        | true => exact beq_iff_eq.mp test
        | false =>
          rw [test] at same
          simp [guard] at same
      cases z with
      | elems => simp [selStep] at step
      | one z =>
        simp only [selStep, same] at step
        split at step
        · exact entries_small holds step
        · cases step
    · exact fold_small (G := Based d s) (based_step fun _ => d.typesIn_of)
        (based_words cut F.roots) _ x fold part (fun k mem => some_ ⟨k, mem⟩)
        (fun z hz => .inl (.inr (grounded z hz))) start.2.2

/-- An atomic statement's binding is given the state it holds, one place. -/
theorem begun_ok (d : RowContext C P Ty) {runs : Nat → String → Option Bool} (checked : Checked d runs) {x : String}
    {ts : List Place} {support : RefSupport}
    (record : atomicBindMatches d.f.act d.node.evs (.binding d.f.act x) ts support = true) {held : Held} {sel : Sel}
    (targets : held.targets = some ts) (base : held.support = support) (hs : held.sel? = some sel) :
    sel.run? = runs d.fn x ∧ Small sel := by
  obtain ⟨y, e, ends, begun, eq⟩ := atomicBindMatches_root record
  obtain rfl := (Root.binding.inj eq).2
  obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
  obtain ⟨o, rfl, rfl⟩ := RowOccupied.atomic_shape record
  have ok := checked _ (d.mem_whole (Ev.mem_of_getLast? ends))
  simp only [Ev.referencesFormed, List.all_eq_true, beq_iff_eq] at ok
  have ok : runs d.fn x = none := ok x begun
  cases held with
  | owned v => simp [Held.sel?] at hs
  | ref q ks =>
    obtain rfl := Option.some.inj hs
    exact ⟨ok.symm, trivial⟩
  | range b es ks => simp [Held.support, Held.base] at base

/-- Every store a row passes holds its reference variables as the table says,
where the store it starts from does. -/
theorem snapshots (d : RowContext C P Ty) (last : EndShaped d)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : Nat → String → Option Bool}
    (checked : Checked d runs) (start : Kinds d runs d.m.store) :
    ∀ (k : Nat) (s : Store), k ≤ (RowEvent.accesses d.events).length → d.snapshot k = some s → Kinds d runs s := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro s le snap
  cases k with
  | zero =>
    obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists [] (List.nil_prefix)
    have here := (d.toRowRun.position_of_boundary _ _ _ cut0).2.2.2.1
    obtain ⟨rfl, _⟩ := RowShape.start_cut cut0
    have none_ : (d.captures []).accesses = 0 := rfl
    rw [none_, snap] at here
    rw [Option.some.inj here]
    exact start
  | succ k =>
    obtain ⟨x, index⟩ := d.toRowRun.access_at k (by omega)
    have next := x.snapshot_after
    rw [index, snap] at next
    obtain rfl := Option.some.inj next
    have here : d.snapshot k = some x.before := by
      rw [← index]
      exact x.path.storeBefore
    intro y t decl h sel get hs
    have targets := (RowFormedStep.held_parts hs).1
    have claims : ∀ a value, RowEvent.access a value ∈ x.added → a.claim = true →
        (value.bind Held.targets).isNone = true := fun a value inside => d.claims a value (x.made inside)
    rcases x.advance.reference_origin claims get targets with before | record
    · exact ih k (Nat.lt_succ_self k) x.before (by omega) here y t decl h sel before hs
    rcases (rowPrefixBindings C P Ty d).1.2 x _ _ _ record with
      atomic | ⟨pre, e, post, i, name, split, slot, hroot, source⟩
    · exact begun_ok d checked atomic targets rfl hs
    · obtain rfl := (Root.binding.inj hroot).2
      unfold RowAccess.sourceAt at source
      obtain ⟨_, index', _, s', sel', reads, snap', capture, pick, _⟩ := source
      have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
      obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
      have snap0 := (d.toRowRun.position_of_boundary _ _ _ cut0).2.2.2.1
      obtain rfl : s' = s0 := Option.some.inj (snap'.symm.trans snap0)
      have low : (d.captures pre).accesses ≤ k := by omega
      have before := ih _ (Nat.lt_succ_of_le low) s' (by omega) snap0
      have bound : y ∈ e.boundRefs := List.mem_of_getElem? slot
      obtain ⟨p, sel1, reads1, place, capture1, _, _, _, _, fresh⟩ :=
        (((rowPrefixBindings C P Ty d).2 pre s' prior0 cut0).2 e post split) y bound
      obtain rfl : sel1 = sel' := congrArg (fun y : Store × Sel × List (Nat × Place) => y.2.1)
        (Option.some.inj (capture1.symm.trans capture))
      have eq := RowBinding.record_held targets pick
      have same : h.sel? = some sel1 := by
        rw [eq]
        cases sel1 <;> rfl
      obtain rfl := Option.some.inj (hs.symm.trans same)
      exact formed_ok d last named checked split cut0 before bound place capture1 fresh

/-- So does the store a row ends in. -/
theorem final (d : RowContext C P Ty) (last : EndShaped d)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : Nat → String → Option Bool}
    (checked : Checked d runs) (start : Kinds d runs d.m.store) : Kinds d runs d.store := by
  have pos := d.toRowRun.position_of_boundary _ _ _ d.toRowRun.finalBoundary
  exact snapshots d last named checked start _ d.store (Nat.le_of_eq pos.2.1) pos.2.2.2.1

end Rows

end Kernel.ReferenceKinds
