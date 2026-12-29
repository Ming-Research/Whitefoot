import Whitefoot.OwnProofs.CaptureArrival
import Whitefoot.OwnProofs.CapturePrefix

/-! # Captures at the destination of a selected edge -/

namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

/-- A frame can retain its previous assignment, with the actual selections
still located, or renew the assignment from the choices on a single edge.
Neither case asks that a comparison's answer already hold. -/
inductive FrameValues (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (j : Nat) (dest : AState Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (old next : Valuation) : Prop where
  | kept
      (unchanged : next = old)
      (located : ∀ h ∈ dest.holders, h.invalid = none → h.name ∈ reboundAt b j →
        holderLocated tc old s rt act h = true)
  | renewed {incoming : AState Ty} {reads : List (Nat × Nat)}
      {chosen : Holder Ty → Option (RowSelection Ty)}
      (shape : CaptureFresh.sourceShape b = true)
      (compatible : CaptureFresh.compatible b j reads = true)
      (holders : Joins.Holders (fun _ => True) incoming.holders)
      (retained : Joins.Carries j (incoming.holders.map (Holder.atHeader j (reboundAt b j))) dest.holders)
      (choices : ∀ h ∈ incoming.holders, h.invalid = none →
        ∃ w, chosen h = some w ∧ w.Known tc old act s rt b h)
      (values : next = CaptureFresh.renew j (edgePick incoming chosen) reads old)

theorem FrameValues.carried {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {dest : AState Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {old next : Valuation}
    (settled : (analyzeBody tc pr b).pass.ins[j]? = some (some dest))
    (arrival : FrameValues tc pr b j dest s rt act old next) :
    CapturesCarried tc (reboundAt b j) dest old next s act ∧ HeaderLayouts tc (reboundAt b j) dest next s rt act := by
  cases arrival with
  | kept unchanged located =>
    subst next
    refine ⟨fun h mem valid => ⟨?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩,
      fun h mem valid rebound _ => located h mem valid rebound⟩
    intro rebound _
    have choice := located h mem valid rebound
    cases held : s.root? (.binding act h.name) with
    | none => simp [holderLocated, held] at choice
    | some current =>
      cases targets : current.targets with
      | none => simp [holderLocated, held, targets] at choice
      | some places =>
        simp only [holderLocated, held, targets] at choice
        simp only [holderSelected, held, targets]
        obtain ⟨l, belongs, fits⟩ := List.any_eq_true.mp choice
        exact List.any_eq_true.mpr ⟨l, belongs, (Bool.and_eq_true_iff.mp fits).1⟩
  | renewed shape compatible holders retained choices values =>
    rw [values]
    exact renew_after_edge shape settled compatible holders retained choices

/-- Running destinations and newly suspended callers consume the local
choices. A caller that remains suspended takes the previous frame's
entire assignment directly from the two machine stacks. -/
theorem captures_kept_on {C P : Type} [Code C P] {c : C} {env : Env}
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} {m n : Machine P} {src : StepSource}
    {old renewed : ActId → Valuation}
    (sourceValues : ∀ f, val m f = old f.act)
    (targetValues : ∀ f, val n f = CapturePrefix.nextValues m n old renewed f.act)
    (landings : ∀ t t' st st' g g', Reaches c env (Machine.start c) m → src ≠ .terminate →
      stepAt c env m src = some n →
      m.strand? t = some st → g ∈ st.frames → n.strand? t' = some st' → g'.act = g.act →
      ((∃ rest, st'.frames = g' :: rest) ∨
        ∃ rest head rest', st.frames = g :: rest ∧ st'.frames = head :: rest' ∧ g' ∈ rest') →
      ∀ fn j b a, nodeOf g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      FrameValues tc (pr fn) b j a n.store (stackRootTy prog nodeOf st'.frames n.store)
        g'.act (old g.act) (CapturePrefix.nextValues m n old renewed g'.act)) :
    CapturesKeptOn c env tc pr prog nodeOf val m n src := by
  intro t t' st st' g g' reach active step before mem after same
  have landed := landings t t' st st' g g' reach active step before mem after same
  refine ⟨?_, ?_, ?_⟩
  · intro rest top fn j b a point body settled
    rw [sourceValues, targetValues]
    exact (landed (.inl ⟨rest, top⟩) fn j b a point body settled).carried settled
  · intro rest head rest' stack stack' pending fn j b a point body settled
    rw [sourceValues, targetValues]
    exact (landed (.inr ⟨rest, head, rest', stack, stack', pending⟩) fn j b a point body settled).carried settled
  · intro f rest f' rest' stack older stack' older'
    rw [sourceValues, targetValues]
    exact CapturePrefix.waiting_values before after stack stack' older older' same

end Kernel.CaptureArrival
