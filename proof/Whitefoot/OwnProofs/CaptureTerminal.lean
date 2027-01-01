module

public import Whitefoot.OwnProofs.TargetIdentities

/-! # Captures at the last machine

An ending row keeps the old point even when its writes changed a binding.
Only the implications in the two capture judgments apply there. -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

theorem fixed_captures (tc : TypeCells Ty) (b : Body Ty) (a : AState Ty) (v : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) :
    CapturesCarried tc [] a v v s act ∧ HeaderLayouts tc b [] a v s rt act := by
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

private theorem frozen_of_joint {tc : TypeCells Ty} {b : Body Ty} {v : Valuation} {s : Store}
    {rt : Root → Option Ty} {act : ActId} {g : Holder Ty}
    (joint : holderWithHandle tc b v s rt act g = true) :
    (s.root? (.binding act g.name)).any Held.intoFrozen = true := by
  unfold holderWithHandle at joint
  cases he : s.root? (.binding act g.name) with
  | none => simp [he] at joint
  | some held =>
    rw [he] at joint
    exact (Bool.and_eq_true_iff.mp (show (held.intoFrozen && _) = true from joint)).1

private theorem selected_of_joint {tc : TypeCells Ty} {b : Body Ty} {v : Valuation} {s : Store}
    {rt : Root → Option Ty} {act : ActId} {g : Holder Ty}
    (joint : holderWithHandle tc b v s rt act g = true) :
    holderSelected tc v s act g = true := by
  unfold holderWithHandle at joint
  unfold holderSelected
  cases he : s.root? (.binding act g.name) with
  | none => simp [he] at joint
  | some held =>
    rw [he] at joint
    obtain ⟨inside, hit⟩ := Bool.and_eq_true_iff.mp (show (held.intoFrozen && _) = true from joint)
    obtain ⟨l, mem, both⟩ := List.any_eq_true.mp hit
    have holds := (Bool.and_eq_true_iff.mp both).1
    cases ht : held.targets with
    | none =>
      cases held with
      | owned => cases inside
      | ref | range => cases ht
    | some ts =>
      rw [ht] at holds
      simp only [ht]
      exact List.any_eq_true.mpr ⟨l, mem, holds⟩

/-- At the last point prefer the old reading when it still suffices. A typed
selection, or one in a frozen value together with its handle, is a selection
too, and a reference has to keep only one of the two. A selection alone
suffices when there is neither. No test requires an obsolete binding. -/
private theorem last_reading (tc : TypeCells Ty) (b : Body Ty) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (old : Valuation) (g : Holder Ty) :
    ∃ v, ((∃ w, holderSelected tc w s act g = true) → holderSelected tc v s act g = true) ∧
      (((s.root? (.binding act g.name)).any Held.intoFrozen && b.isRef g.name) = false →
        (∃ w, holderLocated tc w s rt act g = true) → holderLocated tc v s rt act g = true) ∧
      (b.isRef g.name = true →
        (∃ w, holderWithHandle tc b w s rt act g = true) → holderWithHandle tc b v s rt act g = true) := by
  by_cases frozen : ((s.root? (.binding act g.name)).any Held.intoFrozen && b.isRef g.name) = true
  · have no {p : Prop} (out : ((s.root? (.binding act g.name)).any Held.intoFrozen && b.isRef g.name) = false) : p :=
      Bool.noConfusion (frozen.symm.trans out)
    by_cases keep : holderWithHandle tc b old s rt act g = true
    · exact ⟨old, fun _ => selected_of_joint keep, fun out _ => no out, fun _ _ => keep⟩
    by_cases joint : ∃ w, holderWithHandle tc b w s rt act g = true
    · obtain ⟨w, hw⟩ := joint
      exact ⟨w, fun _ => selected_of_joint hw, fun out _ => no out, fun _ _ => hw⟩
    by_cases any : ∃ w, holderSelected tc w s act g = true
    · by_cases selected : holderSelected tc old s act g = true
      · exact ⟨old, fun _ => selected, fun out _ => no out, fun _ h => (joint h).elim⟩
      obtain ⟨w, hw⟩ := any
      exact ⟨w, fun _ => hw, fun out _ => no out, fun _ h => (joint h).elim⟩
    exact ⟨old, fun h => (any h).elim, fun out _ => no out, fun _ h => (joint h).elim⟩
  have outside {p : Prop} (ref : b.isRef g.name = true)
      (h : ∃ w, holderWithHandle tc b w s rt act g = true) : p := by
    obtain ⟨w, hw⟩ := h
    exact (frozen (Bool.and_eq_true_iff.mpr ⟨frozen_of_joint hw, ref⟩)).elim
  by_cases keep : holderLocated tc old s rt act g = true
  · exact ⟨old, fun _ => selected_of_located keep, fun _ _ => keep, outside⟩
  by_cases typed : ∃ w, holderLocated tc w s rt act g = true
  · obtain ⟨w, hw⟩ := typed
    exact ⟨w, fun _ => selected_of_located hw, fun _ _ => hw, outside⟩
  by_cases selected : holderSelected tc old s act g = true
  · exact ⟨old, fun _ => selected, fun _ h => (typed h).elim, outside⟩
  by_cases any : ∃ w, holderSelected tc w s act g = true
  · obtain ⟨w, hw⟩ := any
    exact ⟨w, fun _ => hw, fun _ h => (typed h).elim, outside⟩
  exact ⟨old, fun h => (any h).elim, fun _ h => (typed h).elim, outside⟩

/-- The input of a head gives each rebound holder its own symbols.
Combine the final readings by name, leaving all other symbols alone. No
location here enters a frozen value, so no handle has symbols of its own. -/
theorem terminal_captures (tc : TypeCells Ty) (b : Body Ty) (a : AState Ty) (old : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) (j : Nat) (rb : List String)
    (unique : ∀ x ∈ a.holders, ∀ y ∈ a.holders, x.name = y.name → x = y)
    (plain : ∀ g ∈ a.holders, ∀ l ∈ g.targets, l.handlePart = none)
    (named : ∀ g ∈ a.holders, g.invalid = none → g.name ∈ rb →
      ∀ l ∈ g.targets, ∀ i ∈ l.known.steps.flatMap StepR.syms,
        ∃ r p e, i = .header j g.name r p e)
    (fixed : ∀ v : Valuation, (∀ i, (∀ g r p e, i ≠ .header j g r p e) → v i = old i) →
      ∀ g ∈ a.holders, g.name ∉ rb →
        (∀ l ∈ g.targets, ∀ i ∈ l.syms, v i = old i) ∧
        ∀ d ∈ g.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → v i = old i) :
    ∃ v, CapturesCarried tc rb a old v s act ∧ HeaderLayouts tc b rb a v s rt act := by
  classical
  let read := fun g => (last_reading tc b s rt act old g).choose
  have ok := fun g => (last_reading tc b s rt act old g).choose_spec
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
  · intro g mem valid reb
    refine ⟨fun out existsLoc => ?_, fun ref existsJoint => ?_, ?_⟩
    · have hit : holderLocated tc (read g) s rt act g = true := (ok g).2.1 out existsLoc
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
    · have hit : holderWithHandle tc b (read g) s rt act g = true := (ok g).2.2 ref existsJoint
      unfold holderWithHandle at hit ⊢
      cases he : s.root? (.binding act g.name) with
      | none => simp [he] at hit
      | some held =>
        rw [he] at hit
        obtain ⟨inside, hit⟩ := Bool.and_eq_true_iff.mp (show (held.intoFrozen && _) = true from hit)
        obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
        obtain ⟨holds, through⟩ := Bool.and_eq_true_iff.mp both
        have same : l.viaHandle tc b v s rt act held = l.viaHandle tc b (read g) s rt act held := by
          simp only [Loc.viaHandle, plain g mem l hl, Option.any_none]
        show (held.intoFrozen && _) = true
        exact Bool.and_eq_true_iff.mpr ⟨inside, List.any_eq_true.mpr ⟨l, hl, Bool.and_eq_true_iff.mpr
          ⟨(locHolds_congr l _ _ (agree g mem valid reb l hl)).trans holds, same.trans through⟩⟩⟩
    · intro held _ q _ _ ⟨w, l, hl, k, hk, _⟩
      rw [plain g mem l hl] at hk
      cases hk

end Kernel.CaptureArrival
