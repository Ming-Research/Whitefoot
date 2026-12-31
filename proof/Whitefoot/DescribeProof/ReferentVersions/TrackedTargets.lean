module

public import Whitefoot.DescribeProof.ReferentVersions.Origins

/-! # Targets of future acts below tracked formal roots (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart

/-- A write entry keeps the original referent tracked even if the
parameter now holds a different reference. The target need not be used
by an act that executes. -/
theorem AtFormals.trackedTargets {σ : StateSetting} {st : State σ} {v : SValuation}
    {a : ArrivalAt σ} {row : List RowEntry} {alive : String → Prop}
    (before : AtFormals st v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (cover : CoversUnder σ st a v) (later : List (Act σ)) :
    TargetVersionsAt (fun r => ∀ d, st.formal? r = some d → Tracked row alive r d) st v later where
  contents := by
    intro act mem ref path place t target selected tracked known
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    obtain ⟨ver, ty, _, root, type, _, holds⟩ := before.current laws cover formal
    have here := tracked d formal
    obtain ⟨V, value⟩ := Option.isSome_iff_exists.mp (holds.present here)
    refine ⟨ver, ty, V, root, type, value, ?_⟩
    rw [Iterations.projection_mode formal, ← value]
    exact holds.base here
  elements := by
    intro act mem ref path place t target selected tracked i rest below more d formal mode
      b es ks cap j p slot ver w root value
    obtain ⟨_, _, _, found, _, saved, holds⟩ := before.current laws cover formal
    cases Option.some.inj (found.symm.trans root)
    exact holds.filled (tracked d formal) b es ks (Option.some.inj (saved.symm.trans cap)) j p slot w value

/-- Apply the same argument after any taken prefix, including the empty
one. The row comes from the activation at the origin. -/
theorem OriginCases.trackedTargets {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (cases_ : OriginCases R src m prior s id p.fn row known used)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p st a inputs)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out) {v : SValuation}
    (given : out v) (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) :
    TargetVersionsAt (fun r => ∀ d, (st.applyAll pre).formal? r = some d →
      Tracked row (fun x => used x ∧ formalValid (st.applyAll pre) b x = true) r d)
      (st.applyAll pre) v post :=
  (cases_.values know accepts origin listed taken (cases_.lasts listed b) v given cover).trackedTargets
    know.laws cover post

end Kernel.ReferentVersions
