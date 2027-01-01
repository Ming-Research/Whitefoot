module

public import Whitefoot.OwnProofs.TargetIdentities

/-! # Captures at the last machine

An ending row keeps the old point even when its writes changed a binding.
Only the implications in the two capture judgments apply there. -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

theorem fixed_captures (tc : TypeCells Ty) (a : AState Ty) (v : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) :
    CapturesCarried tc [] a v v s act ∧ HeaderLayouts tc [] a v s rt act := by
  constructor
  · intro g _ _
    exact ⟨fun h => (by cases h), fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  · intro g _ _ h
    cases h

private theorem selected_of_located {tc : TypeCells Ty} {v : Valuation} {s : Store}
    {rt : Root → Option Ty} {act : ActId} {g : Holder Ty}
    (located : holderLocated tc v s rt act g = true) :
    holderSelected tc v s act g = true := by
  unfold holderLocated at located
  unfold holderSelected
  cases he : s.root? (.binding act g.name) with
  | none => simp [he] at located
  | some held =>
    cases ht : held.targets with
    | none => simp [he, ht] at located
    | some ts =>
      simp only [he, ht] at located
      simp only [ht]
      obtain ⟨l, mem, both⟩ := List.any_eq_true.mp located
      exact List.any_eq_true.mpr ⟨l, mem, (Bool.and_eq_true_iff.mp both).1⟩

/-- At the last point prefer the old reading when it still suffices.
A typed selection satisfies both tests. A selection alone suffices when
there is no layout witness. Neither test requires an obsolete binding. -/
private theorem last_reading (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (old : Valuation) (g : Holder Ty) :
    ∃ v, ((∃ w, holderSelected tc w s act g = true) → holderSelected tc v s act g = true) ∧
      ((∃ w, holderLocated tc w s rt act g = true) → holderLocated tc v s rt act g = true) := by
  by_cases keep : holderLocated tc old s rt act g = true
  · exact ⟨old, fun _ => selected_of_located keep, fun _ => keep⟩
  by_cases typed : ∃ w, holderLocated tc w s rt act g = true
  · obtain ⟨w, hw⟩ := typed
    exact ⟨w, fun _ => selected_of_located hw, fun _ => hw⟩
  by_cases selected : holderSelected tc old s act g = true
  · exact ⟨old, fun _ => selected, fun h => (typed h).elim⟩
  by_cases any : ∃ w, holderSelected tc w s act g = true
  · obtain ⟨w, hw⟩ := any
    exact ⟨w, fun _ => hw, fun h => (typed h).elim⟩
  exact ⟨old, fun h => (any h).elim, fun h => (typed h).elim⟩

/-- The input of a head gives each rebound holder its own symbols.
Combine the final readings by name, leaving all other symbols alone. -/
theorem terminal_captures (tc : TypeCells Ty) (a : AState Ty) (old : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) (j : Nat) (rb : List String)
    (unique : ∀ x ∈ a.holders, ∀ y ∈ a.holders, x.name = y.name → x = y)
    (named : ∀ g ∈ a.holders, g.invalid = none → g.name ∈ rb →
      ∀ l ∈ g.targets, ∀ i ∈ l.known.steps.flatMap StepR.syms,
        ∃ r p e, i = .header j g.name r p e)
    (fixed : ∀ v : Valuation, (∀ i, (∀ g r p e, i ≠ .header j g r p e) → v i = old i) →
      ∀ g ∈ a.holders, g.name ∉ rb →
        (∀ l ∈ g.targets, ∀ i ∈ l.syms, v i = old i) ∧
        ∀ d ∈ g.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → v i = old i) :
    ∃ v, CapturesCarried tc rb a old v s act ∧ HeaderLayouts tc rb a v s rt act := by
  classical
  let read := fun g => (last_reading tc s rt act old g).choose
  have ok := fun g => (last_reading tc s rt act old g).choose_spec
  let atName (x : String) : Valuation :=
    if h : ∃ g ∈ a.holders, g.name = x then read h.choose else old
  let v : Valuation := fun i => match i with
    | .header k x _ _ _ => if k = j then atName x i else old i
    | .at _ => old i
  have same : ∀ i, (∀ g r p e, i ≠ .header j g r p e) → v i = old i := by
    intro i hi
    cases i with
    | «at» => rfl
    | header k x r p e =>
      have ne : k ≠ j := fun eq => hi x r p e (by rw [eq])
      simp [v, ne]
  have agree (g : Holder Ty) (mem : g ∈ a.holders) (valid : g.invalid = none) (reb : g.name ∈ rb)
      (l : Loc Ty) (hl : l ∈ g.targets) :
      ∀ i ∈ l.known.steps.flatMap StepR.syms, v i = read g i := by
    intro i hi
    obtain ⟨r, p, e, rfl⟩ := named g mem valid reb l hl i hi
    have h : ∃ x ∈ a.holders, x.name = g.name := ⟨g, mem, rfl⟩
    have eq := unique _ h.choose_spec.1 g mem h.choose_spec.2
    simp only [v, ↓reduceIte, atName, dite_eq_left h, eq]
  refine ⟨v, ?_, ?_⟩
  · intro g mem valid
    refine ⟨?_, fixed v same g mem⟩
    intro reb existsSel
    have hit : holderSelected tc (read g) s act g = true := (ok g).1 existsSel
    unfold holderSelected at hit ⊢
    cases he : s.root? (.binding act g.name) with
    | none => simp [he] at hit
    | some held =>
      cases ht : held.targets with
      | none => simp [he, ht] at hit
      | some ts =>
        simp only [he, ht] at hit
        simp only [ht]
        obtain ⟨l, hl, holds⟩ := List.any_eq_true.mp hit
        exact List.any_eq_true.mpr ⟨l, hl, (locHolds_congr l _ _ (agree g mem valid reb l hl)).trans holds⟩
  · intro g mem valid reb existsLoc
    have hit : holderLocated tc (read g) s rt act g = true := (ok g).2 existsLoc
    unfold holderLocated at hit ⊢
    cases he : s.root? (.binding act g.name) with
    | none => simp [he] at hit
    | some held =>
      cases ht : held.targets with
      | none => simp [he, ht] at hit
      | some ts =>
        simp only [he, ht] at hit
        simp only [ht]
        obtain ⟨l, hl, holds⟩ := List.any_eq_true.mp hit
        refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
        have syms := agree g mem valid reb l hl
        unfold Loc.knownTyped at holds ⊢
        rw [locHolds_congr l _ _ syms, TargetIdentities.bases_congr _ _ syms]
        exact holds

end Kernel.CaptureArrival
