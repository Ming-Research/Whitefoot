module

public import Whitefoot.RowCover
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.ViewsProof.Positions

/-!
# What a path selects in a later store it reaches in an earlier one [WIN-2, EFF-5]

`reached_back`: where a path selects, in a later store, a place over `d`, it
selects one over `d` in an earlier store too, a last `next` read as `free` and a
last `last` as `filled`, if each storage it steps through selects alike in the
two (`StorageAlike`) and no place touched in between covers `d`. The walk from
the root keeps the elements over `d` at their positions (`Sees`): a slot that
the length has passed over in between was touched, so it is none of them.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins

variable {T : Type} {tc : TypeCells T} {val : Valuation} {E S : Store} {d : Place} {Tch : Place → Prop}

/-! ## One step -/

/-- A place the selection reaches covers `d`. -/
def Over (d : Place) (x : Sel) : Prop := ∃ w ∈ x.reach, w.covers d = true

/-- The second selection holds what the first does over `d`: the same place, or
a range from the same base with each element over `d` at its position. -/
def Sees (d : Place) : Sel → Sel → Prop
  | .one p, .one q => p = q
  | .elems b es, .elems b' es' => b = b' ∧ (b.keyed = true → es = es') ∧
      ∀ (i : Nat) z, es[i]? = some z → z.covers d = true → es'[i]? = some z
  | _, _ => False

theorem sees_refl (x : Sel) : Sees d x x := by
  cases x with
  | one p => exact rfl
  | elems b es => exact ⟨rfl, fun _ => rfl, fun _ _ h _ => h⟩

theorem slots_get {sub : Subscript} {q z : Place} {h c lo hi i : Nat} :
    (slotPlaces sub q h c (offsets lo hi))[i]? = some z ↔
      i < hi - lo ∧ z = q.below (Layout.slotPath (sub.slot h c (i + lo))) := by
  unfold slotPlaces offsets
  by_cases lt : i < hi - lo
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range lt]
    constructor
    · intro e
      exact ⟨lt, (Option.some.inj e).symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    exact ⟨(nomatch ·), fun e => (lt e.1).elim⟩

/-- A filled group's origin stays at zero. A slot lost from the earlier
group would be one of the crossed slots, hence cannot cover this access. -/
theorem filled_sees {q : Place} {t : T} {y : Sel}
    (h : selStep tc val S (.one q) (.part t .filled) = some y)
    (al : StorageAlike tc E S Tch q (.part t .filled))
    (nt : ∀ z, Tch z → z.covers d = false) :
    ∃ y', selStep tc val E (.one q) (.part t .filled) = some y' ∧ Sees d y y' := by
  simp only [selStep] at h
  obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨n', hE, cross⟩ := al.words t rfl n hd c hD
  dsimp only at hs
  subst hs
  refine ⟨.elems q.run (slotPlaces (tc.subscript t) q hd c (offsets 0 n')), ?_,
    rfl, (nomatch ·), ?_⟩
  · simp only [selStep, hE]
    rfl
  · intro i z hz cov
    obtain ⟨lt, rfl⟩ := slots_get.mp hz
    refine slots_get.mpr ⟨?_, rfl⟩
    rcases Nat.lt_or_ge i n' with small | past
    · omega
    have hit := nt _ (cross (i + 0) (by omega) (by omega))
    rw [cov] at hit
    cases hit

/-- Compare the particular free slot used by a continuation. Even when
the position changes, the physical slot belongs to the earlier group.
Membership at the adjusted offset does not authorize the declared index. -/
theorem free_slot_back {q z : Place} {t : T} {n hd c i : Nat}
    (hD : descriptor S q = some (n, hd, c))
    (al : StorageAlike tc E S Tch q (.part t .free))
    (nt : ∀ w, Tch w → w.covers d = false)
    (hz : (slotPlaces (tc.subscript t) q hd c (offsets n c))[i]? = some z)
    (cov : z.covers d = true) :
    ∃ n', descriptor E q = some (n', hd, c) ∧
      let earlier := slotPlaces (tc.subscript t) q hd c (offsets n' c)
      earlier[i]? = some z ∨
        (n ≠ n' ∧ earlier[i]? ≠ some z ∧ n' ≤ i + n ∧ earlier[i + n - n']? = some z) := by
  obtain ⟨n', hE, cross⟩ := al.words t rfl n hd c hD
  refine ⟨n', hE, ?_⟩
  by_cases same : (slotPlaces (tc.subscript t) q hd c (offsets n' c))[i]? = some z
  · exact .inl same
  have diff : n ≠ n' := by
    rintro rfl
    exact same hz
  obtain ⟨lt, rfl⟩ := slots_get.mp hz
  have bound : n' ≤ i + n := by
    apply Nat.le_of_not_gt
    intro past
    have hit := nt _ (cross (i + n) (by omega) (by omega))
    rw [cov] at hit
    cases hit
  refine .inr ⟨diff, same, bound, slots_get.mpr ⟨by omega, ?_⟩⟩
  rw [Nat.sub_add_cancel bound]

/-- The branch requiring an access origin must identify a specific slot
over the target, both positions and the failure at the original position.
An origin change alone does not require this branch. -/
theorem free_sees_or_displaced {q : Place} {t : T} {y : Sel}
    (h : selStep tc val S (.one q) (.part t .free) = some y)
    (al : StorageAlike tc E S Tch q (.part t .free))
    (nt : ∀ z, Tch z → z.covers d = false) :
    ∃ y', selStep tc val E (.one q) (.part t .free) = some y' ∧
      (Sees d y y' ∨ ∃ n n' hd c i z, descriptor S q = some (n, hd, c) ∧
        descriptor E q = some (n', hd, c) ∧ n ≠ n' ∧ y.places[i]? = some z ∧
        z.covers d = true ∧ y'.places[i]? ≠ some z ∧ n' ≤ i + n ∧
        y'.places[i + n - n']? = some z) := by
  simp only [selStep] at h
  obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨n', hE, _⟩ := al.words t rfl n hd c hD
  dsimp only at hs
  subst hs
  refine ⟨.elems q.run (slotPlaces (tc.subscript t) q hd c (offsets n' c)), ?_, ?_⟩
  · simp only [selStep, hE]
    rfl
  apply Classical.byContradiction
  intro neither
  apply neither
  refine .inl ⟨rfl, (nomatch ·), ?_⟩
  intro i z hz cov
  obtain ⟨m, hm, casesAt⟩ := free_slot_back (i := i) hD al nt hz cov
  rw [hE] at hm
  cases hm
  rcases casesAt with same | ⟨diff, miss, bound, shifted⟩
  · exact same
  · exact (neither (.inr ⟨_, _, _, _, i, z, hD, hE, diff, hz, cov, miss, bound, shifted⟩)).elim

/-- A step from one storage that selects alike, no part of a window, selects in
the earlier store what it does in the later one over `d`. -/
theorem one_sees {q : Place} {a : StepR T} {y : Sel} (h : selStep tc val S (.one q) a = some y) (nd : a ≠ .deref)
    (np : ∀ t w, a ≠ .part t w) (al : StorageAlike tc E S Tch q a) (nt : ∀ z, Tch z → z.covers d = false) :
    ∃ y', selStep tc val E (.one q) a = some y' ∧ Sees d y y' := by
  cases a with
  | deref => exact absurd rfl nd
  | field i => cases h; exact ⟨_, rfl, sees_refl _⟩
  | payload v i => cases h; exact ⟨_, rfl, sees_refl _⟩
  | measure m => cases h; exact ⟨_, rfl, sees_refl _⟩
  | key i =>
    simp only [selStep] at h
    split at h
    · rename_i k t ps hg
      obtain ⟨k', t', ps', hE⟩ := al.parts _ _ _ hg
      refine ⟨y, ?_, sees_refl y⟩
      simp only [selStep, hE]
      exact h
    · cases h
  | keys i =>
    simp only [selStep] at h
    split at h
    · rename_i k t ps hg
      obtain ⟨k', t', ps', hE⟩ := al.parts _ _ _ hg
      refine ⟨y, ?_, sees_refl y⟩
      simp only [selStep, hE]
      exact h
    · cases h
  | index t i =>
    simp only [selStep] at h
    obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n', hE, _⟩ := al.words t rfl n hd c hD
    refine ⟨y, ?_, sees_refl y⟩
    simp only [selStep, hE]
    exact hs
  | range t lo hi =>
    simp only [selStep] at h
    obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n', hE, _⟩ := al.words t rfl n hd c hD
    refine ⟨y, ?_, sees_refl y⟩
    simp only [selStep, hE]
    exact congrArg some hs
  | segAll t =>
    simp only [selStep] at h
    obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n', hE, _⟩ := al.words t rfl n hd c hD
    refine ⟨y, ?_, sees_refl y⟩
    simp only [selStep, hE]
    exact congrArg some hs
  | segment t i =>
    simp only [selStep] at h
    split at h
    · rename_i v n hd c hg hD
      obtain ⟨⟨a, b⟩, hx, hs⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n', hE, _⟩ := al.words t rfl n hd c hD
      obtain ⟨v', hv', ex⟩ := al.segments t i v rfl hg
      refine ⟨y, ?_, sees_refl y⟩
      simp only [selStep, hv', hE, ex, hx]
      exact congrArg some hs
    · cases h
  | page t k =>
    simp only [selStep] at h
    obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n', hE, cross⟩ := al.words t rfl n hd c hD
    dsimp only at hs
    subst hs
    refine ⟨.elems q.run (slotPlaces (tc.subscript t) q hd c
      (offsets (val k * tc.pageSize t) (min ((val k + 1) * tc.pageSize t) n'))), ?_, rfl, (nomatch ·), ?_⟩
    · simp only [selStep, hE]
      rfl
    · intro i z hz cov
      obtain ⟨lt, rfl⟩ := slots_get.mp hz
      refine slots_get.mpr ⟨?_, rfl⟩
      rcases Nat.lt_or_ge (i + val k * tc.pageSize t) n' with small | large
      · omega
      · have hit := nt _ (cross (i + val k * tc.pageSize t) (by omega) (by omega))
        rw [cov] at hit
        cases hit
  | part t w => exact absurd rfl (np t w)

/-- A window's part, the last step of a path: `free` holds in the earlier store
the slot over `d` that is `next` in the later one, and `filled` the one that is
`last`. -/
theorem part_sees {q : Place} {t : T} {w : WinPart} {y : Sel} {write : Bool}
    (h : selStep tc val S (.one q) (.part t w) = some y) (al : StorageAlike tc E S Tch q (.part t w))
    (nt : ∀ z, Tch z → z.covers d = false) (hy : ∃ z ∈ y.accessed write, z.covers d = true) :
    ∃ y', selStep tc val E (.one q) (.part t w.duringCall) = some y' ∧
      ∃ z ∈ y'.accessed write, z.covers d = true := by
  simp only [selStep] at h
  obtain ⟨⟨n, hd, c⟩, hD, hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨n', hE, cross⟩ := al.words t rfl n hd c hD
  dsimp only at hs
  subst hs
  have same : ∀ es : List Place, (Sel.elems q.run es).accessed write = es := by
    intro es
    cases write <;> rfl
  obtain ⟨z, hz, cov⟩ := hy
  rw [same] at hz
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
  refine ⟨.elems q.run (slotPlaces (tc.subscript t) q hd c (partOffsets w.duringCall n' c)), ?_,
    _, (same _).symm ▸ List.mem_map.mpr ⟨o, ?_, rfl⟩, cov⟩
  · simp only [selStep, hE]
    rfl
  · have clear : ¬ (min n n' ≤ o ∧ o < max n n') := by
      rintro ⟨a, b⟩
      have hit := nt _ (cross o a b)
      rw [cov] at hit
      cases hit
    cases w with
    | next =>
      simp only [partOffsets] at ho
      split at ho
      · obtain rfl := List.mem_singleton.mp ho
        exact mem_offsets.mpr ⟨by omega, by omega⟩
      · cases ho
    | last =>
      simp only [partOffsets] at ho
      split at ho
      · obtain rfl := List.mem_singleton.mp ho
        exact mem_offsets.mpr ⟨by omega, by omega⟩
      · cases ho
    | filled =>
      have ho := mem_offsets.mp ho
      exact mem_offsets.mpr ⟨by omega, by omega⟩
    | free =>
      have ho := mem_offsets.mp ho
      exact mem_offsets.mpr ⟨by omega, by omega⟩

/-- A step from the elements of a range. -/
theorem elems_sees {b : RunBase} {es : List Place} {x' : Sel} {a : StepR T} {y : Sel} (sees : Sees d (.elems b es) x')
    (h : selStep tc val S (.elems b es) a = some y) (nd : a ≠ .deref) (over : Over d y) :
    ∃ y', selStep tc val E x' a = some y' ∧ Sees d y y' := by
  cases x' with
  | one q => exact sees.elim
  | elems b' es' =>
    obtain ⟨rfl, all, each⟩ := sees
    cases a with
    | deref => exact absurd rfl nd
    | index t i =>
      simp only [selStep] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w, hw, cov⟩ := over
      obtain rfl := List.mem_singleton.mp (show w ∈ [z] from hw)
      refine ⟨.one w, ?_, rfl⟩
      simp only [selStep, each _ _ hz cov]
      rfl
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · rename_i keyed
        cases h
        refine ⟨.elems b ((es'.drop (val lo)).take (val hi - val lo)), ?_, rfl, fun k => (keyed k).elim, ?_⟩
        · simp only [selStep]
          rw [ite_eq_right keyed]
        · intro i z hz cov
          rw [List.getElem?_take] at hz ⊢
          split at hz
          · rename_i lt
            rw [ite_eq_left lt, List.getElem?_drop]
            rw [List.getElem?_drop] at hz
            exact each _ _ hz cov
          · cases hz
    | measure m =>
      by_cases keyed : b.keyed = true
      · obtain rfl := all keyed
        exact ⟨y, h, sees_refl y⟩
      · simp [selStep, keyed] at h
    | field => simp [selStep] at h
    | payload => simp [selStep] at h
    | key => simp [selStep] at h
    | keys => simp [selStep] at h
    | segAll => simp [selStep] at h
    | segment => simp [selStep] at h
    | page => simp [selStep] at h
    | part => simp [selStep] at h

/-! ## A walk -/

theorem over_accessed {x : Sel} {write : Bool} (h : ∃ z ∈ x.accessed write, z.covers d = true) : Over d x := by
  obtain ⟨z, hz, cov⟩ := h
  refine ⟨z, ?_, cov⟩
  cases write with
  | false => exact hz
  | true => exact Sel.places_reach hz

theorem sees_accessed {x x' : Sel} {write : Bool} (sees : Sees d x x')
    (h : ∃ z ∈ x.accessed write, z.covers d = true) : ∃ z ∈ x'.accessed write, z.covers d = true := by
  obtain ⟨z, hz, cov⟩ := h
  cases x with
  | one p =>
    cases x' with
    | one q =>
      obtain rfl : p = q := sees
      exact ⟨z, hz, cov⟩
    | elems => exact sees.elim
  | elems b es =>
    cases x' with
    | one => exact sees.elim
    | elems b' es' =>
      obtain ⟨rfl, all, each⟩ := sees
      by_cases keyed : b.keyed = true
      · obtain rfl := all keyed
        exact ⟨z, hz, cov⟩
      · have same : ∀ xs : List Place, (Sel.elems b xs).accessed write = xs := by
          intro xs
          cases write with
          | true => rfl
          | false => simp [Sel.accessed, Sel.reach, keyed]
        rw [same] at hz ⊢
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
        exact ⟨z, List.mem_iff_getElem?.mpr ⟨i, each i z hi cov⟩, cov⟩

variable [DecidableEq T]

theorem over_start {ss : List (StepR T)} {x y : Sel} (nd : .deref ∉ ss)
    (h : ss.foldl (ovStep tc val S) (some x) = some y) (hy : Over d y) : Over d x := by
  obtain ⟨w, hw, cov⟩ := hy
  have enc : Encloses (some x) y.places y.base? :=
    enclose_prefix (tc := tc) (v := val) (st := S) ss (some x) (fun s hs e => nd (e ▸ hs))
      (by rw [h]; exact RowComparison.encloses_self y)
  obtain ⟨a, ha, le⟩ := RowComparison.reach_under enc w hw
  exact ⟨a, ha, ov_covers_trans le cov⟩

theorem step_sees {x x' y : Sel} {a : StepR T} (sees : Sees d x x') (h : selStep tc val S x a = some y)
    (nd : a ≠ .deref) (np : ∀ t w, a ≠ .part t w) (over : Over d y)
    (al : ∀ w, x = .one w → Tch w ∨ StorageAlike tc E S Tch w a) (nt : ∀ z, Tch z → z.covers d = false) :
    ∃ y', selStep tc val E x' a = some y' ∧ Sees d y y' := by
  cases x with
  | elems b es => exact elems_sees sees h nd over
  | one q =>
    cases x' with
    | elems => exact sees.elim
    | one q' =>
      obtain rfl : q = q' := sees
      rcases al q rfl with hit | al
      · obtain ⟨w, hw, cov⟩ := over_start (tc := tc) (val := val) (S := S) (ss := [a]) (x := .one q) (y := y)
          (fun m => nd (List.mem_singleton.mp m).symm) h over
        obtain rfl := List.mem_singleton.mp (show w ∈ [q] from hw)
        rw [nt _ hit] at cov
        cases cov
      · exact one_sees h nd np al nt

omit [DecidableEq T] in
theorem Sees.one {x y : Sel} (h : Sees d x y) (w : Place) (eq : x = .one w) : y = .one w := by
  subst x
  cases y with
  | one q => exact congrArg Sel.one (show w = q from h).symm
  | elems => exact h.elim

omit [DecidableEq T] in
theorem walk_sees.foldl_none {st : Store} : ∀ ss : List (StepR T), ss.foldl (ovStep tc val st) none = none
  | [] => rfl
  | _ :: ss => walk_sees.foldl_none ss

/-- The walk of a path's steps in the two stores, from selections that hold the
same over `d`. A single place keeps its identity, including at a cut. -/
theorem walk_sees (nt : ∀ z, Tch z → z.covers d = false) {write : Bool} : ∀ (ss : List (StepR T)) (x x' y : Sel),
    .deref ∉ ss → (∀ s ∈ ss.dropLast, ∀ t w, s ≠ .part t w) → Sees d x x' →
    ss.foldl (ovStep tc val S) (some x) = some y →
    (∀ (k : Nat) (step : StepR T) (w : Place), ss[k]? = some step →
      (ss.take k).foldl (ovStep tc val S) (some x) = some (.one w) → Tch w ∨ StorageAlike tc E S Tch w step) →
    (∃ z ∈ y.accessed write, z.covers d = true) →
    ∃ y', (stepsDuringCall ss).foldl (ovStep tc val E) (some x') = some y' ∧
      (∃ z ∈ y'.accessed write, z.covers d = true) ∧ (∀ w, y = .one w → y' = .one w)
  | [], x, x', y, _, _, sees, h, _, hy => by
    obtain rfl := Option.some.inj h
    exact ⟨x', rfl, sees_accessed sees hy, sees.one⟩
  | [a], x, x', y, nd, _, sees, h, al, hy => by
    have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
    have h : selStep tc val S x a = some y := h
    have al : ∀ w, x = .one w → Tch w ∨ StorageAlike tc E S Tch w a :=
      fun w e => al 0 a w rfl (congrArg some e)
    by_cases part : ∃ t w, a = .part t w
    · obtain ⟨t, w, rfl⟩ := part
      cases x with
      | elems => simp [selStep] at h
      | one q =>
        cases x' with
        | elems => exact sees.elim
        | one q' =>
          obtain rfl : q = q' := sees
          rcases al q rfl with hit | al
          · obtain ⟨z, hz, cov⟩ := over_start (tc := tc) (val := val) (S := S) (ss := [.part t w]) (x := .one q) (y := y)
              nd h (over_accessed hy)
            obtain rfl := List.mem_singleton.mp (show z ∈ [q] from hz)
            rw [nt _ hit] at cov
            cases cov
          · obtain ⟨y', hy', hit⟩ := part_sees h al nt hy
            refine ⟨y', hy', hit, ?_⟩
            rintro w' rfl
            simp only [selStep] at h
            obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
            cases eq
    · have np : ∀ t w, a ≠ .part t w := fun t w e => part ⟨t, w, e⟩
      obtain ⟨y', hy', sees'⟩ := step_sees sees h ne np (over_accessed hy) al nt
      have same : a.duringCall = a := by
        cases a with
        | part t w => exact absurd rfl (np t w)
        | _ => rfl
      refine ⟨y', ?_, sees_accessed sees' hy, sees'.one⟩
      show selStep tc val E x' a.duringCall = some y'
      rw [same]
      exact hy'
  | a :: b :: rest, x, x', y, nd, np, sees, h, al, hy => by
    have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
    have nd' : .deref ∉ b :: rest := fun m => nd (List.mem_cons_of_mem _ m)
    have h : (b :: rest).foldl (ovStep tc val S) (selStep tc val S x a) = some y := h
    cases first : selStep tc val S x a with
    | none =>
      rw [first, walk_sees.foldl_none] at h
      cases h
    | some z =>
      rw [first] at h
      obtain ⟨z', hz', sees'⟩ := step_sees sees first ne
        (np a (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest)]; exact List.mem_cons_self))
        (over_start nd' h (over_accessed hy)) (fun w e => al 0 a w rfl (congrArg some e)) nt
      obtain ⟨y', hy', hit⟩ := walk_sees nt (b :: rest) z z' y nd'
        (fun s hs => np s (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest)]
          exact List.mem_cons_of_mem _ hs)) sees' h
        (fun k step w hk hw => al (k + 1) step w hk (by
          rw [List.take_succ_cons, List.foldl_cons]
          show List.foldl _ (selStep tc val S x a) _ = _
          rw [first]
          exact hw)) hy
      refine ⟨y', ?_, hit⟩
      show (stepsDuringCall (b :: rest)).foldl (ovStep tc val E) (selStep tc val E x' a) = some y'
      rw [hz']
      exact hy'

/-! ## A location and the words its positions read -/

omit [DecidableEq T] in
theorem alike_measure {q : Place} {a : StepR T} {m : Nat} (h : StorageAlike tc E S Tch q a) :
    StorageAlike tc E S Tch q (.measure m) :=
  ⟨fun _ e => (by cases e), h.parts, fun _ _ _ e => (by cases e)⟩

omit [DecidableEq T] in
/-- The steps before a step of a list and those after it. -/
theorem steps_split {ss : List (StepR T)} {k : Nat} {a : StepR T} (h : ss[k]? = some a) :
    ss.take k ++ [a] ++ ss.drop (k + 1) = ss := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons lt, List.take_append_drop]

/-- What `reached_back` asks of the steps from one start. -/
structure StepsAlike (tc : TypeCells T) (val : Valuation) (E S : Store) (Tch : Place → Prop) (start : Option Sel)
    (ss : List (StepR T)) : Prop where
  plain : .deref ∉ ss
  part : ∀ s ∈ ss.dropLast, ∀ t w, s ≠ .part t w
  alike : ∀ (k : Nat) (step : StepR T) (w : Place), ss[k]? = some step →
    (ss.take k).foldl (ovStep tc val S) start = some (.one w) → Tch w ∨ StorageAlike tc E S Tch w step

omit [DecidableEq T] in
/-- At the first difference of two walks, both have reached the same storage.
A step from captured elements depends only on the elements and the offsets. -/
private theorem changed_step {start : Option Sel} {ss : List (StepR T)} {y : Sel}
    (sel : ss.foldl (ovStep tc val S) start = some y)
    (diff : ss.foldl (ovStep tc val E) start ≠ some y) :
    ∃ k step w, ss[k]? = some step ∧
      (ss.take k).foldl (ovStep tc val S) start = some (.one w) ∧
      (ss.take k).foldl (ovStep tc val E) start = some (.one w) ∧
      ∃ z, selStep tc val S (.one w) step = some z ∧ selStep tc val E (.one w) step ≠ some z := by
  induction ss generalizing start with
  | nil => exact absurd sel diff
  | cons a ss ih =>
    rw [List.foldl_cons] at sel diff
    by_cases eq : ovStep tc val E start a = ovStep tc val S start a
    · rw [eq] at diff
      obtain ⟨k, step, w, here, now, old, lost⟩ := ih sel diff
      refine ⟨k + 1, step, w, here, now, ?_, lost⟩
      rwa [List.take_succ_cons, List.foldl_cons, eq]
    cases start with
    | none => exact absurd rfl eq
    | some x =>
      cases x with
      | elems b es => cases a <;> exact absurd rfl eq
      | one w =>
        change selStep tc val E (.one w) a ≠ selStep tc val S (.one w) a at eq
        cases h : selStep tc val S (.one w) a with
        | some z => exact ⟨0, a, w, rfl, rfl, rfl, z, h, fun e => eq (e.trans h.symm)⟩
        | none =>
          change ss.foldl (ovStep tc val S) (selStep tc val S (.one w) a) = some y at sel
          rw [h, walk_sees.foldl_none] at sel
          cases sel

omit [DecidableEq T] in
/-- A changed selection under a common base requires a write covering that
base, or a change of length at a part or page. Ordinary indexing uses the
captured offset even when the length changes. Bounds are a separate judgment. -/
theorem StepsAlike.changed {start : Option Sel} {ss : List (StepR T)} {y : Sel}
    (h : StepsAlike tc val E S Tch start ss) (sel : ss.foldl (ovStep tc val S) start = some y)
    (diff : ss.foldl (ovStep tc val E) start ≠ some y) :
    ∃ k step w, ss[k]? = some step ∧
      (ss.take k).foldl (ovStep tc val S) start = some (.one w) ∧
      (ss.take k).foldl (ovStep tc val E) start = some (.one w) ∧
      (Tch w ∨ ((∃ t i, step = .page t i) ∨ (∃ t p, step = .part t p)) ∧
        wordAt E w Layout.len ≠ wordAt S w Layout.len) := by
  obtain ⟨k, step, w, here, now, old, z, hz, lost⟩ := changed_step sel diff
  refine ⟨k, step, w, here, now, old, ?_⟩
  rcases h.alike k step w here now with touch | al
  · exact .inl touch
  right
  have nd : step ≠ .deref := fun e => h.plain (e ▸ List.mem_iff_getElem?.mpr ⟨k, here⟩)
  cases step with
  | deref => exact absurd rfl nd
  | field | payload | measure => exact absurd hz lost
  | key | keys =>
    simp only [selStep] at hz lost
    split at hz
    · rename_i b t ps hv
      obtain ⟨b', t', ps', hv'⟩ := al.parts b t ps hv
      rw [hv'] at lost
      exact absurd hz lost
    · cases hz
  | segment t i =>
    simp only [selStep] at hz lost
    split at hz
    · rename_i v n hd cap hv desc
      obtain ⟨v', hv', ext⟩ := al.segments t i v rfl hv
      obtain ⟨n', desc', _⟩ := al.words t rfl n hd cap desc
      simp only [hv', desc', ext] at lost
      exact absurd hz lost
    · cases hz
  | index t _ | range t _ _ | segAll t | page t _ | part t _ =>
    cases desc : descriptor S w with
    | none => simp [selStep, desc] at hz
    | some d =>
      obtain ⟨n, hd, cap⟩ := d
      obtain ⟨n', desc', _⟩ := al.words t rfl n hd cap desc
      simp only [selStep, desc, desc'] at hz lost
      first
      | exact absurd hz lost
      | refine ⟨by first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, rfl⟩, fun same => ?_⟩
        obtain rfl := Option.some.inj ((ov_desc_words desc').1.symm.trans (same.trans (ov_desc_words desc).1))
        exact absurd hz lost

theorem StepsAlike.back {start : Option Sel} {ss : List (StepR T)} (h : StepsAlike tc val E S Tch start ss)
    (nt : ∀ z, Tch z → z.covers d = false) {write : Bool} {y : Sel} (sel : ss.foldl (ovStep tc val S) start = some y)
    (hy : ∃ z ∈ y.accessed write, z.covers d = true) :
    ∃ y', (stepsDuringCall ss).foldl (ovStep tc val E) start = some y' ∧
      ∃ z ∈ y'.accessed write, z.covers d = true := by
  cases start with
  | none =>
    rw [walk_sees.foldl_none] at sel
    cases sel
  | some x =>
    obtain ⟨y', eq, hit, _⟩ := walk_sees nt ss x x y h.plain h.part (sees_refl x) sel h.alike hy
    exact ⟨y', eq, hit⟩

omit [DecidableEq T] in
/-- The word a position reads is found through the steps before it. -/
theorem StepsAlike.word {start : Option Sel} {ss s : List (StepR T)} (h : StepsAlike tc val E S Tch start ss)
    (mem : s ∈ positionSteps tc ss) : StepsAlike tc val E S Tch start s := by
  obtain ⟨k, x, m, hx, _, rfl⟩ := ViewsProof.mem_positionSteps.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have len : (ss.take k).length = k := by rw [List.length_take]; omega
  refine ⟨fun mem => ?_, fun s hs => ?_, fun j step w hj hw => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.plain (List.mem_of_mem_take mem)
    · cases List.mem_singleton.mp mem
  · rw [List.dropLast_concat] at hs
    refine h.part s ?_
    rw [List.dropLast_eq_take]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    have small : i < k := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_take_of_lt (by omega)]
    rwa [List.getElem?_take_of_lt small] at hi
  · rcases Nat.lt_or_ge j k with small | large
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt small] at hj
      rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)] at hw
      exact h.alike j step w hj hw
    · have last : j = k := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rw [List.length_append, len, List.length_singleton] at this
        omega
      subst last
      rw [List.getElem?_append_right (by omega), len, Nat.sub_self] at hj
      obtain rfl := Option.some.inj hj
      rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self] at hw
      exact (h.alike j x w hx hw).imp id alike_measure

/-- Each storage that a location and its known prefix step through selects alike
in the two stores, whose roots are the same for the location. -/
structure LocAlike (tc : TypeCells T) (val : Valuation) (E S : Store) (Tch : Place → Prop) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) : Prop where
  root : rootSel E act l.known.root = rootSel S act l.known.root
  known : StepsAlike tc val E S Tch (rootSel S act l.known.root) l.known.steps
  suffix : ∀ a t suffix measured, l = .cover a t suffix measured → StepsAlike tc val E S Tch (targets t) suffix

/-! ## Steps read as a call reaches them -/

omit [DecidableEq T] in
theorem during_append {bs : List (StepR T)} (ne : bs ≠ []) : ∀ as : List (StepR T),
    stepsDuringCall (as ++ bs) = as ++ stepsDuringCall bs
  | [] => rfl
  | a :: as => by
    have ih := during_append ne as
    cases e : as ++ bs with
    | nil => exact absurd (List.append_eq_nil_iff.mp e).2 ne
    | cons b rest =>
      rw [e] at ih
      show stepsDuringCall (a :: (as ++ bs)) = a :: (as ++ stepsDuringCall bs)
      rw [e, ← ih]
      rfl

omit [DecidableEq T] in
theorem duringCall_twice (a : StepR T) : a.duringCall.duringCall = a.duringCall := by
  cases a with
  | part t w => cases w <;> rfl
  | _ => rfl

omit [DecidableEq T] in
/-- A list of steps is empty, or it has a last step, which alone a call reads
apart. -/
theorem during_cases (ss : List (StepR T)) : (ss = [] ∧ stepsDuringCall ss = []) ∨
    ∃ as a, ss = as ++ [a] ∧ stepsDuringCall ss = as ++ [a.duringCall] := by
  rcases List.eq_nil_or_concat ss with rfl | ⟨as, a, eq⟩
  · exact .inl ⟨rfl, rfl⟩
  · obtain rfl : ss = as ++ [a] := eq.trans (by simp)
    exact .inr ⟨as, a, rfl, during_append (List.cons_ne_nil a []) as⟩

omit [DecidableEq T] in
theorem during_twice (ss : List (StepR T)) : stepsDuringCall (stepsDuringCall ss) = stepsDuringCall ss := by
  rcases during_cases ss with ⟨rfl, _⟩ | ⟨as, a, rfl, eq⟩
  · rfl
  · rw [eq, during_append (List.cons_ne_nil _ [])]
    show as ++ [a.duringCall.duringCall] = _
    rw [duringCall_twice]

omit [DecidableEq T] in
theorem alike_during {q : Place} {a : StepR T} (h : StorageAlike tc E S Tch q a) :
    StorageAlike tc E S Tch q a.duringCall := by
  cases a with
  | part t w => exact ⟨h.words, h.parts, fun _ _ _ e => nomatch e⟩
  | _ => exact h

omit [DecidableEq T] in
theorem StepsAlike.during {start : Option Sel} {ss : List (StepR T)} (h : StepsAlike tc val E S Tch start ss) :
    StepsAlike tc val E S Tch start (stepsDuringCall ss) := by
  rcases during_cases ss with ⟨rfl, _⟩ | ⟨as, a, rfl, eq⟩
  · exact h
  rw [eq]
  refine ⟨fun mem => ?_, fun s hs => ?_, fun k step w hk hw => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.plain (List.mem_append_left _ mem)
    · refine h.plain (List.mem_append_right _ (List.mem_singleton.mpr ?_))
      have mem := List.mem_singleton.mp mem
      cases a <;> first
        | rfl
        | cases mem
  · rw [List.dropLast_concat] at hs
    exact h.part s (by rw [List.dropLast_concat]; exact hs)
  · rcases Nat.lt_or_ge k as.length with small | large
    · rw [List.getElem?_append_left small] at hk
      rw [List.take_append_of_le_length (Nat.le_of_lt small)] at hw
      refine h.alike k step w ?_ ?_
      · rw [List.getElem?_append_left small]
        exact hk
      · rw [List.take_append_of_le_length (Nat.le_of_lt small)]
        exact hw
    · have last : k = as.length := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        rw [List.length_append, List.length_singleton] at this
        omega
      subst last
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hk
      obtain rfl := Option.some.inj hk
      rw [List.take_append_of_le_length (Nat.le_refl _)] at hw
      refine (h.alike as.length a w ?_ ?_).imp id alike_during
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [List.take_append_of_le_length (Nat.le_refl _)]
        exact hw

/-- `StepsAlike.back` of steps read as written or as a call reaches them. -/
theorem StepsAlike.back_either {start : Option Sel} {ss : List (StepR T)} (h : StepsAlike tc val E S Tch start ss)
    (nt : ∀ z, Tch z → z.covers d = false) {write : Bool} {y : Sel} (during : Bool)
    (sel : (if during then stepsDuringCall ss else ss).foldl (ovStep tc val S) start = some y)
    (hy : ∃ z ∈ y.accessed write, z.covers d = true) :
    ∃ y', (stepsDuringCall ss).foldl (ovStep tc val E) start = some y' ∧
      ∃ z ∈ y'.accessed write, z.covers d = true := by
  cases during with
  | false => exact h.back nt sel hy
  | true =>
    have back := h.during.back nt sel hy
    rwa [during_twice] at back

/-- What a path selects in the later store over `d`, or a word its positions read
there, it reaches over `d` in the earlier one as a call does. -/
theorem reached_back {o : OverlapAt T} {act : ActId} {targets : Nat × String → Option Sel} {write : Bool} {a : CodePath}
    {l l₀ : Loc T} (res : o.resolve a = some l) (alike : LocAlike o.tc val E S Tch act targets l)
    (nt : ∀ z, Tch z → z.covers d = false) (mem : l₀ ∈ o.reached write a) {y : Sel} (during : Bool)
    (sel : (if during then l₀.duringCall else l₀).select o.tc val S act targets = some y)
    (hy : ∃ z ∈ y.accessed write, z.covers d = true) :
    ∃ l₁ ∈ o.reached write a, ∃ y', l₁.duringCall.select o.tc val E act targets = some y' ∧
      ∃ z ∈ y'.accessed write, z.covers d = true := by
  refine ⟨l₀, mem, ?_⟩
  have path : ∀ {s : List (StepR T)}, l₀ = .path ⟨l.known.root, s⟩ →
      StepsAlike o.tc val E S Tch (rootSel S act l.known.root) s →
      ∃ y', l₀.duringCall.select o.tc val E act targets = some y' ∧ ∃ z ∈ y'.accessed write, z.covers d = true := by
    rintro s rfl h
    obtain ⟨y', hy', hit⟩ := h.back_either nt during (by cases during <;> exact sel) hy
    refine ⟨y', ?_, hit⟩
    show (stepsDuringCall s).foldl (ovStep o.tc val E) (rootSel E act l.known.root) = some y'
    rw [alike.root]
    exact hy'
  have cover : ∀ {k : RPlace T} {t : Nat × String} {s : List (StepR T)} {m : Bool}, l₀ = .cover k t s m →
      StepsAlike o.tc val E S Tch (targets t) s →
      ∃ y', l₀.duringCall.select o.tc val E act targets = some y' ∧ ∃ z ∈ y'.accessed write, z.covers d = true := by
    rintro k t s m rfl h
    exact h.back_either nt during (by cases during <;> exact sel) hy
  unfold OverlapAt.reached at mem
  rw [res] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · cases l₀ with
    | path p => exact path rfl alike.known
    | cover k t s m => exact cover rfl (alike.suffix k t s m rfl)
  · cases write with
    | true => cases mem
    | false =>
      cases l with
      | path p =>
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
        exact path rfl (alike.known.word hs)
      | cover k t suf m =>
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
          exact path rfl (alike.known.word hs)
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
          exact cover rfl ((alike.suffix k t suf m rfl).word hs)

end CallProof
end Kernel
