import Whitefoot.DescribeProof.CalleeEnds.Transport
import Whitefoot.SuppliedConditions

/-!
# What a supplied declaration promises (part L8, #2189)

The supplied flag excludes generated postconditions even for a result
whose type carries invariants. A close includes its handed-back state's
invariants in the contract the caller reads. They remain separate from
the postconditions the trusted result meets.
-/

namespace Kernel.DescribeProof.CalleeEnds

open ClauseReads FramesAlike StateProof

theorem no_carried_posts {σ : StateSetting} {info : CallInfo σ} (flag : info.ctx.supplied = true) :
    info.carriedPosts = [] := by
  unfold CallInfo.carriedPosts
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  unfold invariantPositions at hp
  simp only [flag, ↓reduceIte, List.append_nil] at hp
  split at hp
  · cases hp
  obtain ⟨⟨x, ty⟩, _, mem⟩ := List.mem_flatMap.1 hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  intro bad
  cases bad

theorem supplied_result {R : Reader} {src : SourceProgram} (laws : StateLaws (R.setting src))
    (reads : R.Reads src) {t : CallTarget} {sig : EntrySig (R.setting src)} {ty written d}
    (decl : DeclarationAgrees R src t sig ty written d) {info : CallInfo (R.setting src)}
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (shape : ReturnShape info)
    {xs params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting}
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    {root : Root} {before after : Store} {hist : (R.setting src).History}
    (meets : ResultMeets (R.setting src) sig ty xs root before after hist result.held)
    {a1 a2 : ArrivalAt (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    (args : ReturnArgs (R.setting src) st info v params)
    (same : SameArguments info xs params before after a1.store a2.store hist a2.history)
    (first : ConstantsKept (R.setting src).toRelSetting before a1.store)
    (last : ConstantsKept (R.setting src).toRelSetting after a2.store)
    (close : t.closes = true → ∀ e ∈ Prelude.closedInvariants (R.setting src) ty,
      ExitHolds (R.setting src).toRelSetting
        (returnFrame (R.setting src) params result a1.store a2.store a2.history)
        info.contract.result (e.atResult info.contract.result)) :
    ResultGiven R src info a1 a2 params result := by
  have promised := contract.trans decl.contract
  have name : info.contract.result = sig.contract.result := congrArg Contract.result promised
  have typeEq := resultTy.trans decl.result.1
  obtain ⟨⟨w, hw⟩, typed, holds⟩ := meets
  refine ⟨⟨named.1, named.2, w, hw, ?_⟩, ?_, ?_⟩
  · rw [hw] at typed
    rw [typeEq]
    exact typed_of_typedHeld typed
  · intro e he
    have mem : e.atResult info.contract.result ∈ info.returnClauses :=
      List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
    rw [promised, Contract.promising] at he
    rcases List.mem_append.1 he with written | extra
    · let r : RootEntry (R.setting src).toRelSetting := ⟨sig.contract.result, root, result.held, ty⟩
      have like := same.like (r := r) (t := result) first last name.symm named.1 rfl (named.2.trans typeEq).symm
      have outside : info.contract.result ∉ info.ctx.params.map (·.1) := by
        rw [← args.1, List.map_map]
        exact (List.nodup_cons.1 args.2.1).1
      refine exitHolds_like like trivial _ (fun _ _ => trivial)
        (read_parameter laws (fun x u k hk => (reads.constants x u k hk).1) shape outside mem) ?_
      rw [name]
      exact holds e written
    · split at extra
      · next closing => exact close closing e extra
      · cases extra
  · intro s hs
    rw [no_carried_posts (info := info) (by rw [ctx, decl.supplied])] at hs
    cases hs

end Kernel.DescribeProof.CalleeEnds
