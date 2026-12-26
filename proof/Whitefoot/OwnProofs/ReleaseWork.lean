import Whitefoot.Realizes

/-! # Release work at a subplace and at its owning root [STOR-3] -/

namespace Kernel.RowOwners

def EmptyParts (ps : Parts) : Prop := ps.handles = [] ∧ ps.allocations = 0

theorem empty_agg {h t ps} :
    (Owned.agg h t ps).releaseWork = false ↔ h = false ∧ EmptyParts ps := by
  cases h <;> simp [Owned.releaseWork, Owned.handles, Owned.allocations, EmptyParts]

theorem empty_full {v ps} :
    EmptyParts (.full v ps) ↔ v.releaseWork = false ∧ EmptyParts ps := by
  simp [EmptyParts, Parts.handles, Parts.allocations, Owned.releaseWork, and_assoc,
    and_left_comm, and_comm]

theorem empty_get {ps : Parts} {i : Nat} {v : Owned}
    (he : EmptyParts ps) (hg : ps.get? i = some (some v)) : v.releaseWork = false := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> cases hg
    exact (empty_full.mp he).1
  | succ i ih =>
    cases ps with
    | nil => cases hg
    | vacant ps => exact ih (ps := ps) he hg
    | full _ ps => exact ih (empty_full.mp he).2 hg

/-- The entries of a map with no release work hold none. -/
def EmptySparse (s : Sparse) : Prop := s.handles = [] ∧ s.allocations = 0

theorem empty_keyed {s : Sparse} : (Owned.keyed s).releaseWork = false ↔ EmptySparse s := by
  simp [Owned.releaseWork, Owned.handles, Owned.allocations, EmptySparse]

theorem empty_cell {k ps tail} :
    EmptySparse (.cell k ps tail) ↔ EmptyParts ps ∧ EmptySparse tail := by
  simp [EmptySparse, EmptyParts, Sparse.handles, Sparse.allocations, and_assoc, and_left_comm, and_comm]

private theorem empty_find : ∀ {s : Sparse} {i : Nat} {ps : Parts}, EmptySparse s →
    s.find? i = some ps → EmptyParts ps
  | .nil _, _, _, _, hf => by simp [Sparse.find?] at hf
  | .cell k qs tail, i, ps, he, hf => by
    obtain ⟨hq, ht⟩ := empty_cell.mp he
    simp only [Sparse.find?] at hf
    split at hf
    · cases hf
    split at hf
    · cases hf
      exact hq
    · exact empty_find ht hf

/-- An entry of such a map, or the default of an absent key, holds none. -/
theorem empty_entry {s : Sparse} {i : Nat} {x : Owned} (he : EmptySparse s)
    (hg : s.get i = some x) : x.releaseWork = false := by
  unfold Sparse.get at hg
  cases hf : s.find? i with
  | none =>
    rw [hf] at hg
    have hx : Sparse.absent s.numbers i = x := Option.some.inj hg
    subst hx
    simp [Owned.releaseWork, Sparse.absent_handles, Sparse.absent_allocations]
  | some ps =>
    rw [hf] at hg
    have hp := empty_find he hf
    cases ps with
    | nil => simp [Sparse.unpack] at hg
    | vacant r =>
      have hx : Owned.agg false 1 (.vacant r) = x := Option.some.inj hg
      subst hx
      exact empty_agg.mpr ⟨rfl, hp⟩
    | full v r =>
      have hx : Owned.agg false 1 (.full v r) = x := Option.some.inj hg
      subst hx
      exact empty_agg.mpr ⟨rfl, hp⟩

/-- A part of a value with no release work holds none. -/
theorem empty_at {v w : Owned} {path : Path}
    (empty : v.releaseWork = false) (get : v.at? path = some w) : w.releaseWork = false := by
  induction path generalizing v with
  | nil =>
    cases get
    exact empty
  | cons i rest ih =>
    cases v with
    | agg hp tag ps =>
      simp only [Owned.at?] at get
      split at get <;> try contradiction
      rename_i child found
      exact ih (empty_get (empty_agg.mp empty).2 found) get
    | keyed e =>
      simp only [Owned.at?] at get
      split at get <;> try contradiction
      rename_i child found
      exact ih (empty_entry (empty_keyed.mp empty) found) get
    | _ => cases get

/-- What a recorded selector names holds release work: a key set its own
storage, a handle its object. -/
theorem backed_work {x : Option Held} (live : selectorBacked x = true) :
    ∃ v, x = some (.owned v) ∧ v.releaseWork = true := by
  unfold selectorBacked at live
  split at live
  · rename_i ps
    refine ⟨_, rfl, ?_⟩
    cases h : (Owned.agg true 0 ps).releaseWork with
    | true => rfl
    | false => cases (empty_agg.mp h).1
  · exact ⟨_, rfl, by simp [Owned.releaseWork, Owned.handles]⟩
  · cases live

/-- Each selector contributes release work to its owner, including inside
a map entry or the payload of a variant. -/
theorem selector_owner {s : Store} {q : Place} (live : selectorBacked (s.get? q) = true) :
    (s.root? q.root).any Held.releaseWork = true := by
  obtain ⟨_, get, work⟩ := backed_work live
  unfold Store.get? at get
  cases path : q.path with
  | nil =>
    rw [path] at get
    change s.root? q.root = _ at get
    rw [get]
    exact work
  | cons i rest =>
    rw [path] at get
    cases hr : s.root? q.root with
    | none => simp [hr] at get
    | some h =>
      cases h with
      | owned v =>
        simp only [hr] at get
        obtain ⟨w, hw, eq⟩ := Option.map_eq_some_iff.mp get
        cases eq
        change v.releaseWork = true
        cases hv : v.releaseWork with
        | true => rfl
        | false => exact absurd (empty_at hv hw) (by simp [work])
      | _ => simp [hr] at get

end Kernel.RowOwners
