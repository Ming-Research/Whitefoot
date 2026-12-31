module

public import Whitefoot.OwnProofs.SlotOfFit
public import Whitefoot.OwnProofs.SourceHandles
public import Whitefoot.OwnProofs.ReleaseWalks

/-! # Types at occupied paths of partially moved values -/

@[expose] public section


namespace Kernel.HandleOrigin

open HandleTypes

variable {T : Type} {tc : TypeCells T} {t e : T} {n i tag : Nat} {hp : Bool}
  {ps : Parts} {ex : List Path} {l : Path} {v w : Owned} {o : ObjId}

private theorem field_type (fit : fitsF tc (n + 1) t (.agg hp tag ps) ex = true)
    (top : ex.contains [] = false) (el : tc.elem t = none)
    (get : (Owned.agg hp tag ps).at? (i :: l) = some (.handle o)) :
    ∃ u, partTy tc t (.agg hp tag ps) i = some u := by
  have read := get
  simp only [Owned.at?] at read
  split at read
  · rename_i child found
    simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el] at fit
    have parts := fit.2
    cases vs : tc.variants t with
    | nil =>
      simp only [vs] at parts
      split at parts
      · have empty := ReleaseWalks.words_handles ps (Bool.and_eq_true_iff.mp parts).1
        exact (bare_of_handles (v := .agg hp tag ps) empty _ _ get).elim
      · exact (by simpa only [partTy, vs] using partsFitF_ty _ _ _ _ _ parts found)
    | cons x xs =>
      simp only [vs, Bool.and_eq_true] at parts
      cases fs : (x :: xs)[tag]? with
      | none => simp [fs] at parts
      | some ys =>
        simp only [fs] at parts
        simpa only [partTy, vs, fs, Option.getD_some] using partsFitF_ty _ _ _ _ _ parts.2 found
  · contradiction

private theorem through_slots {a b c slots : Owned} {rest : Parts}
    (a0 : a.handles = []) (b0 : b.handles = []) (c0 : c.handles = [])
    (r0 : rest.handles = []) (notHandle : ∀ x, slots ≠ .handle x)
    (get : (Owned.agg hp tag (.full a (.full b (.full c (.full slots rest))))).at? (i :: l) =
      some (.handle o)) : i = Layout.slots ∧ ∃ j tail, l = j :: tail := by
  match i with
  | 0 => exact (bare_of_handles a0 l o get).elim
  | 1 => exact (bare_of_handles b0 l o get).elim
  | 2 => exact (bare_of_handles c0 l o get).elim
  | 3 =>
    cases l with
    | nil => exact (notHandle o (Option.some.inj get)).elim
    | cons j tail => exact ⟨rfl, j, tail, rfl⟩
  | j + 4 => exact (bare_of_handles (v := .agg hp tag rest) r0 (j :: l) o get).elim

private theorem storage_path (fit : fitsF tc (n + 1) t (.agg hp tag ps) ex = true)
    (top : ex.contains [] = false) (el : tc.elem t = some e)
    (get : (Owned.agg hp tag ps).at? (i :: l) = some (.handle o)) :
    i = Layout.slots ∧ ∃ j tail, l = j :: tail := by
  rcases (storage_fit_except fit top el).1 with keyed | shape
  · obtain ⟨_, _, rfl, _⟩ := keyed_fit_except fit top el keyed
    unfold RowKept.mapParts at get
    exact through_slots rfl rfl rfl rfl (by intro x eq; cases eq) get
  · unfold windowShapedExcept at shape
    split at shape
    · rename_i eq
      cases eq
      simp only [Bool.and_eq_true] at shape
      exact through_slots rfl rfl rfl (ReleaseWalks.after_handles _ shape.1.2)
        (by intro x eq; cases eq) get
    · contradiction

def Clear (ex : List Path) (l : Path) : Prop := ∀ p ∈ ex, ¬ p <+: l

theorem Clear.top (h : Clear ex l) : ex.contains [] = false :=
  Bool.eq_false_iff.mpr fun mem => h [] (List.contains_iff_mem.mp mem) ⟨l, rfl⟩

theorem Clear.down (h : Clear ex (i :: l)) : Clear (pathsUnder ex i) l := by
  rintro p mem ⟨r, eq⟩
  exact h _ (mem_pathsUnder.mp mem) ⟨r, by simp [eq]⟩

/-- Each descent uses the actual parent value, including the selected variant. -/
theorem fit_path (fit : fitsF tc n t v ex = true) (free : Clear ex l)
    (get : v.at? l = some (.handle o)) :
    ∃ u, typeAtPath tc t v l = some u ∧ tc.handle u = true := by
  induction n generalizing t v ex l with
  | zero => cases fit
  | succ n ih =>
    cases l with
    | nil =>
      obtain rfl : v = .handle o := Option.some.inj get
      exact ⟨t, rfl, by simpa only [fitsF, free.top, Bool.false_eq_true, ↓reduceIte] using fit⟩
    | cons i l =>
      cases v with
      | keyed => simp only [fitsF, free.top, Bool.false_eq_true, ↓reduceIte] at fit
      | agg hp tag ps =>
        have shape := fit
        simp only [fitsF, free.top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true'] at shape
        have plain : (tc.primitive t || tc.handle t) = false := by
          rw [shape.1.1.1, shape.1.1.2]; rfl
        cases el : tc.elem t with
        | none =>
          obtain ⟨a, field⟩ := field_type fit free.top el get
          obtain ⟨w, here, wf⟩ := part_fit_except fit free.top el field free.down.top
          rw [show i :: l = [i] ++ l from rfl, ov_at?_append, here] at get
          obtain ⟨u, ty, handle⟩ := ih wf free.down get
          exact ⟨u, typedAt_part plain el field here ty, handle⟩
        | some e =>
          obtain ⟨rfl, j, tail, rfl⟩ := storage_path fit free.top el get
          rw [show Layout.slots :: j :: tail = [Layout.slots, j] ++ tail from rfl, ov_at?_append] at get
          obtain ⟨w, here, below⟩ := Option.bind_eq_some_iff.mp get
          have wf := (storage_fit_except fit free.top el).2 j w here free.down.down.top
          obtain ⟨u, ty, handle⟩ := ih wf free.down.down below
          refine ⟨u, ?_, handle⟩
          cases tail with
          | nil => simpa [typeAtPath, plain, el] using ty
          | cons => simpa [typeAtPath, plain, el, here] using ty
      | _ => cases get

/-- A remaining owner may have empty holes, or occupied ones awaiting a
release. For each occupied hole the release supplies its own fit. -/
structure Retained (tc : TypeCells T) (t : T) (v : Owned) (holes : List Path) : Prop where
  shape : fitsTyExcept tc t v holes = true
  pending : ∀ p ∈ holes, ∀ w, v.at? p = some w →
    ∃ a, typeAtPath tc t v p = some a ∧ fitsTy tc a w = true

theorem Retained.path {s : Store} {r : Root} (shape : Retained tc t v ex)
    (root : s.root? r = some (.owned v)) (get : v.at? l = some (.handle o)) :
    ∃ u, typeAtPath tc t v l = some u ∧ tc.handle u = true := by
  by_cases free : Clear ex l
  · exact fit_path shape.shape free get
  unfold Clear at free
  obtain ⟨p, miss⟩ := Classical.not_forall.mp free
  have mem : p ∈ ex := Classical.byContradiction fun h => miss fun a => (h a).elim
  have pre : p <+: l := Classical.byContradiction fun h => miss fun _ => h
  obtain ⟨tail, rfl⟩ := pre
  rw [ov_at?_append] at get
  obtain ⟨w, atp, inner⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨a, outer, wf⟩ := shape.pending p mem w atp
  obtain ⟨u, ty, handle⟩ := fit_path wf (by intro q h; cases h) inner
  have stored : s.get? ⟨r, []⟩ = some (.owned v) := root
  have sub := CallFill.below stored p
  rw [atp, Option.map_some] at sub
  refine ⟨u, ?_, handle⟩
  rw [← RowKept.walk_owned stored] at outer ⊢
  rw [RowKept.walk_suffix tail _ outer, RowKept.walk_owned sub]
  exact ty

end Kernel.HandleOrigin
