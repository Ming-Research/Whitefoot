import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.NodeAcceptance

/-!
# Release work after a row [OWN-17, STOR-3]

For one binding, track whether it can hold release work. A write anywhere
under it can introduce work, even though a claim may in fact do nothing.
Taking a part can only remove work. Taking the whole clears the binding,
including work introduced earlier in this row.
-/

namespace Kernel.RowOwners

private def EmptyParts (ps : Parts) : Prop := ps.handles = [] ∧ ps.allocations = 0

private theorem empty_agg {h t ps} :
    (Owned.agg h t ps).releaseWork = false ↔ h = false ∧ EmptyParts ps := by
  cases h <;> simp [Owned.releaseWork, Owned.handles, Owned.allocations, EmptyParts]

private theorem empty_full {v ps} :
    EmptyParts (.full v ps) ↔ v.releaseWork = false ∧ EmptyParts ps := by
  simp [EmptyParts, Parts.handles, Parts.allocations, Owned.releaseWork, and_assoc,
    and_left_comm, and_comm]

private theorem empty_get {ps : Parts} {i : Nat} {v : Owned}
    (he : EmptyParts ps) (hg : ps.get? i = some (some v)) : v.releaseWork = false := by
  induction ps generalizing i with
  | nil => cases hg
  | vacant ps ih =>
    cases i with
    | zero => cases hg
    | succ i => exact ih he hg
  | full w ps ih =>
    obtain ⟨hw, ht⟩ := empty_full.mp he
    cases i with
    | zero => cases hg; exact hw
    | succ i => exact ih ht hg

private theorem empty_set {ps qs : Parts} {i : Nat} {w : Option Owned}
    (he : EmptyParts ps) (hw : w.any Owned.releaseWork = false)
    (hs : ps.set? i w = some qs) : EmptyParts qs := by
  induction ps generalizing i qs with
  | nil => cases hs
  | vacant ps ih =>
    cases i with
    | zero =>
      cases w <;> cases hs
      · exact he
      · exact empty_full.mpr ⟨hw, he⟩
    | succ i =>
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ih he h
  | full v ps ih =>
    obtain ⟨hv, ht⟩ := empty_full.mp he
    cases i with
    | zero =>
      cases w <;> cases hs
      · exact ht
      · exact empty_full.mpr ⟨hw, ht⟩
    | succ i =>
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact empty_full.mpr ⟨hv, ih ht h⟩

private theorem empty_remove {v w : Owned} {path : Path} (hv : v.releaseWork = false)
    (hs : v.setAt path none = some w) : w.releaseWork = false := by
  induction path generalizing v w with
  | nil => cases v <;> cases hs
  | cons i rest ih =>
    cases v <;> try cases hs
    rename_i h tag ps
    obtain ⟨rfl, he⟩ := empty_agg.mp hv
    cases rest with
    | nil =>
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact empty_agg.mpr ⟨rfl, empty_set he rfl h⟩
    | cons j tail =>
      simp only [Owned.setAt] at hs
      split at hs <;> try contradiction
      rename_i x hx
      split at hs <;> try contradiction
      rename_i y hy
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact empty_agg.mpr ⟨rfl, empty_set he (ih (empty_get he hx) hy) h⟩

private def work (s : Store) (r : Root) := (s.root? r).any Held.releaseWork

private def track (r : Root) (b : Bool) (a : Access) : Bool :=
  match a.kind with
  | .read => b
  | .write => a.place.root == r || b
  | .consume => a.place != ⟨r, []⟩ && b

private theorem put_other {s t : Store} {p : Place} {r : Root} {w : Option Held}
    (h : s.put p w = some t) (hne : p.root ≠ r) : t.root? r = s.root? r := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at h
    cases h
    exact Store.root?_setRoot_other _ _ (Ne.symm hne)
  | cons i path =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Store.root?_setRoot_other _ _ (Ne.symm hne)

private theorem taken {s t : Store} {p : Place} {r : Root} (hp : s.put p none = some t)
    (ht : work t r = true) : p ≠ ⟨r, []⟩ ∧ work s r = true := by
  by_cases ne : p.root ≠ r
  · exact ⟨fun e => ne (congrArg Place.root e), by rwa [work, put_other hp ne] at ht⟩
  obtain ⟨root, path⟩ := p
  have eq : root = r := not_not.mp ne
  subst root
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    cases hp
    simp [work, Store.root?_setRoot_self] at ht
  | cons i path =>
    refine ⟨by simp, ?_⟩
    simp only [Store.put] at hp
    split at hp <;> try contradiction
    rename_i v hv
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [work, Store.root?_setRoot_self, Option.any, Held.releaseWork] at ht
    simp only [work, hv, Option.any, Held.releaseWork]
    cases h : v.releaseWork with
    | true => rfl
    | false => exact absurd (empty_remove h hw) (by simp [ht])

private theorem tracks {P : Type} {reach : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} {r : Root} {b : Bool}
    (step : RowAdvance reach row s a added next t)
    (ih : work s r = true → b = true) (ht : work t r = true) : track r b a = true := by
  have writing (p : Place) (w : Held) (hp : s.put p (some w) = some t) :
      (p.root == r || b) = true := by
    by_cases he : p.root = r
    · simp [he]
    · rw [work, put_other hp he] at ht
      simp [ih ht]
  cases step with
  | read ha _ _ => subst a; exact ih ht
  | consume ha _ _ hp =>
    obtain ⟨hne, h⟩ := taken hp ht
    subst a
    exact Bool.and_eq_true_iff.mpr ⟨own_bne_of_ne hne, ih h⟩
  | write ha _ hp =>
    subst a
    exact writing _ _ hp
  | claim ha _ _ _ hp =>
    subst a
    split at hp
    · cases hp; simp [track, ih ht]
    · exact writing _ _ hp

private theorem tracked {P : Type} {reach : StrandReach} {row : Row P} {s t : Store}
    {events : List RowEvent} {ctl : Control P} (run : execRow reach row s [] = .ok t events ctl)
    (r : Root) : work t r = true →
      (RowEvent.accesses events).foldl (track r) (work s r) = true := by
  apply execRow_induction reach row s t events ctl run
    (fun u es => work u r = true → (RowEvent.accesses es).foldl (track r) (work s r) = true)
  · exact fun h => h
  · intro row u acc a added next v _ step _ ih hv
    have one := step.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.foldl_append, one]
    exact tracks step ih hv

end Kernel.RowOwners
