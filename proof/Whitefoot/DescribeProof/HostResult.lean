import Whitefoot.EntryReturnStatements
import Whitefoot.StateProof.Basics

/-!
# Host results in the caller's frame (#2192)

A host answers in the store of the concrete row. The caller's symbolic
arrivals can differ from that store. The result and parameters are the
same roots in both frames, so clauses that read no referent only need
agreement on constants, even when other strands step during the wait.
-/

namespace Kernel.DescribeProof.HostCalls

private theorem stable_exit {τ : RelSetting} {f g : RelFrame τ} (same : StateProof.StableFrame f g)
    (name : String) (clause : Stated × Option String) (stable : clause.1.stable = true)
    (holds : ExitHolds τ f name clause) : ExitHolds τ g name clause := by
  rcases clause with ⟨body, _ | variant⟩
  · exact (same.holds body stable).1 holds
  · intro selected
    have test := same.rel (.isV (.name name) false variant) rfl
    exact (same.holds body stable).1 (holds (test.trans selected))

theorem result_in_stores {σ : StateSetting} {sig : EntrySig σ} {ty : σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {root : Root} {value : Held}
    {before after : Store} {history : σ.History} {a1 a2 : ArrivalAt σ}
    (meets : ResultMeets σ sig ty params root before after history value)
    (stable : ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true)
    (entry : ConstantsKept σ.toRelSetting before a1.store)
    (now : ConstantsKept σ.toRelSetting after a2.store) :
    ResultMeets σ sig ty params root a1.store a2.store a2.history value := by
  refine ⟨meets.1, meets.2.1, fun e he => ?_⟩
  refine stable_exit ?_ _ _ (stable e he) (meets.2.2 e he)
  exact ⟨rfl, rfl, entry, now⟩

/-- A supplied declaration has invariant requirements, but contributes
no carried postconditions to the caller's continuation. -/
theorem supplied_invariants {σ : StateSetting} {info : CallInfo σ}
    (supplied : info.ctx.supplied = true) (frame : RelFrame σ.toRelSetting) :
    InvariantsAtReturn σ info frame := by
  intro clause mem
  obtain ⟨p, hp, _⟩ := List.mem_map.1 mem
  obtain ⟨pos, post⟩ := List.mem_filter.1 hp
  simp only [invariantPositions, supplied, ↓reduceIte, List.append_nil] at pos
  split at pos
  · cases pos
  · obtain ⟨_, _, found⟩ := List.mem_flatMap.1 pos
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 found
    cases post

/-- The host result in the frame of the caller. A host target cannot
close a shared object, so its contract adds no close clauses. -/
theorem host_result {R : Reader} {src : SourceProgram} {t : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {root : Root} {value : Held}
    {a1 a2 : ArrivalAt (R.setting src)}
    (agree : DeclarationAgrees R src t sig ty written d)
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (type : info.resultTy = ty)
    (meets : ResultMeets (R.setting src) sig ty params root a1.store a2.store a2.history value) :
    ResultGiven R src info a1 a2 params
      { name := sig.contract.result, root, held := value, ty } := by
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, ordinary]
    simp [Contract.promising]
  obtain ⟨⟨w, held⟩, typed, posts⟩ := meets
  constructor
  · refine ⟨by rw [same], type.symm, w, held, ?_⟩
    rw [held] at typed
    rw [type]
    simp only [typedHeld, Bool.and_eq_true] at typed
    exact typed.2
  · unfold PostconditionsAtReturn
    rw [same]
    exact posts
  · exact supplied_invariants (by rw [ctx]; exact supplied) _

end Kernel.DescribeProof.HostCalls
