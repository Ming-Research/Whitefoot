module

public import Whitefoot.CallProof.CopyDeclarations
public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.ConcurrencyProof.LateSteps

/-! # A root alive at both ends of an interval is alive between them

An activation or an object that has ended does not return, so a reader
gives the lifetime of a declaration at the two ends only. -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p i j t : Nat}

theorem activation_between (run : RunTo c env ms p) (ji : j ≤ i) (it : i ≤ t) (tp : t ≤ p) {act : ActId}
    (first : act ∈ (ms j).store.acts) (last : act ∈ (ms t).store.acts) : act ∈ (ms i).store.acts := by
  have inv (u : Nat) (le : u ≤ p) : FrameStep.Inv (ms u) :=
    FrameStep.inv_reaches (run.started le) (FrameStep.inv_start c)
  have alloc : ∀ u, j ≤ u → u ≤ p → FrameStep.Allocated (ms u) act := by
    intro u
    induction u with
    | zero =>
      intro lo hi
      have eq : j = 0 := by omega
      rw [eq] at first
      exact (inv 0 hi).acts _ first
    | succ u ih =>
      intro lo hi
      by_cases eq : j = u + 1
      · rw [eq] at first
        exact (inv _ hi).acts _ first
      obtain ⟨src, step⟩ := run.2 u (by omega)
      have rel := FrameStep.stepAt_rel (inv u (by omega)) step
      have old := ih (by omega) (by omega)
      exact ⟨Nat.lt_of_lt_of_le old.1 (rel.grow act.1).1,
        FrameStep.reservedGrow old.2 (fun o => (rel.grow o).2)⟩
  induction t with
  | zero =>
    have eq : i = 0 := by omega
    exact eq ▸ last
  | succ t ih =>
    by_cases eq : i = t + 1
    · exact eq ▸ last
    obtain ⟨src, step⟩ := run.2 t (by omega)
    have rel := FrameStep.stepAt_rel (inv t (by omega)) step
    exact ih (by omega) (by omega)
      ((rel.numbered _ last).resolve_right fun no => no (alloc t (by omega) (by omega)))

theorem object_between (run : RunTo c env ms p) (ji : j ≤ i) (it : i ≤ t) (tp : t ≤ p) {o : ObjId}
    (first : (ms j).obj? o ≠ none) (last : (ms t).liveAt o = true) : (ms i).liveAt o = true := by
  have stays : ∀ u, j ≤ u → u ≤ p → (ms u).obj? o ≠ none := by
    intro u lo hi
    cases found : (ms j).obj? o with
    | none => exact absurd found first
    | some ob =>
      obtain ⟨_, later, _⟩ := LateSteps.kindKept (run.started (Nat.le_trans lo hi)) (run.reaches lo hi) found
      rw [later]
      exact Option.some_ne_none _
  induction t with
  | zero =>
    have eq : i = 0 := by omega
    exact eq ▸ last
  | succ t ih =>
    by_cases eq : i = t + 1
    · exact eq ▸ last
    obtain ⟨src, step⟩ := run.2 t (by omega)
    exact ih (by omega) (by omega)
      (HandleOrder.live_before (run.started (by omega)) step last (stays t (by omega) (by omega)))

theorem lifetime_between (run : RunTo c env ms p) (ji : j ≤ i) (it : i ≤ t) (tp : t ≤ p) {r : Root}
    (first : r.inLifetime (ms j)) (last : r.inLifetime (ms t)) : r.inLifetime (ms i) := by
  cases r with
  | binding act name => exact activation_between run ji it tp first last
  | constant _ => exact True.intro
  | state o | frozen o | word o =>
    obtain ⟨_, found, _⟩ := first
    obtain ⟨_, now, live⟩ := last
    exact HandleOrder.there_of_live (object_between run ji it tp
      (by rw [found]; exact Option.some_ne_none _) (HandleOrder.live_of_there now live))

#print axioms lifetime_between

end Kernel.CallProof
