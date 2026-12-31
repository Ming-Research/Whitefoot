module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayCuts
public import Whitefoot.DescribeProof.ReferentVersions.Remaining
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames

/-! # Whole writes at the headers of a function (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof FormsProof

/-- Check the declarations only for overlaid formals of this function.
An untouched parameter may have arbitrary row entries. -/
def BareHeaders (R : Reader) (src : SourceProgram) (fn : String) (row : List RowEntry) : Prop :=
  ∀ (q : SPt) e eacts h est, q.fn = fn →
    SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
    ∀ r d, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (∃ b ∈ row, b.cat = .writes ∧ b.path.param = d.parameter) ∧
      (∀ b ∈ row, b.cat = .writes → b.path.param = d.parameter → b.path.steps = [])

/-- Use the exact list of next states in the transfer, including the
selected input on a back edge. No run reaching the destination is needed. -/
theorem headers_of_bare :
    EveryRun fun R src s id fn row known used history =>
      BareHeaders R src fn row → HeadersUnderCuts R src s id fn row known used history := by
  intro _ formed _ _ _ _ R w permits src env start received H _ m prior _ s id g _ body _ rows
    _ ms p a inputs _ _ name st state acts mid out _ q e eacts h est into enter edge
    alive _ values v given cover _
  have listed := RootsLive.into_listed H.reads into (by intro eq; cases eq)
  have here := (formed R src H.accepts H.reads).2 q (RootsLive.listed_order H.accepts H.reads listed)
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have atHeader : Into.formedIn (R.derives src) (stateAt (R.symbolic src) (R.derives src))
      (nextStates (R.symbolic src) (R.derives src) q) (SymCode.into (R.symbolic src) q) = true := here.2
  rw [into] at atHeader
  have entry : stateAt (R.symbolic src) (R.derives src) e = some est := enter
  simp only [Into.formedIn, entry, Option.map_some, Option.getD_some, Bool.and_eq_true] at atHeader
  have wf := DescribeProof.Formed.accepted_wellFormed R src H.accepts H.reads H.laws
  have first := (Grows.acts H.laws (wf e est enter) atHeader.1.1.1).two
  have same : p.fn = q.fn := by
    rcases edge with eq | next
    · cases eq
      exact ReferencesSelect.incoming_fn H.reads (by rw [into]; exact List.mem_cons_self)
    exact ReferencesSelect.next_fn H.reads next
  refine HeaderCuts.of_bare H.laws first ?_ atHeader.1.1.2 atHeader.2.2 ?_
    cover (values v given cover) (rows q e eacts h est (same.symm.trans name) into enter)
  · rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact first
    have one := List.all_eq_true.mp here.1.1 (p, acts) next
    change (R.stateAt src p).all (·.actsFormed acts) = true at one
    rw [state] at one
    exact (Grows.acts H.laws (wf p st state) one).two
  · rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact .inl rfl
    refine .inr (List.mem_filterMap.mpr ⟨(p, acts), next, ?_⟩)
    change (R.stateAt src p).map (·.applyAll acts) = _
    rw [state]
    rfl

end Kernel.ReferentVersions
