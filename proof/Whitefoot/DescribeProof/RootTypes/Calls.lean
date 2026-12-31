module

public import Whitefoot.DescribeProof.RootTypes.Values
public import Whitefoot.DescribeProof.RootTypes.Code

/-!
# A call's result has the type its declaration gives (#2031)

A call's continuation adds the call's result at the declared type and keeps
it to its end (`callContinuation_value`), so a later point that keeps the
older names reads the result at that type.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- The result of a call has the type the declaration gives, where the call's
continuation ends. -/
theorem callContinuation_value (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : valueTy (callContinuation σ st info) info.result = some info.resultTy := by
  have formed := callFormed_of hf
  have hn := fresh_name formed.formed.fresh
  have h1 := callValued_inv hl w formed
  have h2 := callReadMap_result hl w formed
  have facts := callFacts_quiet hl w hf
  have absent : (callValued σ st info).has info.result = false := by
    cases there : (callValued σ st info).has info.result with
    | false => rfl
    | true =>
      obtain ⟨n, mem, named⟩ := node_of_has there
      obtain ⟨more, nodes, own⟩ := (CallReads.callValued_versions w.wellFormed info formed.formed.nodes).nodes
      rw [nodes] at mem
      rcases List.mem_append.1 mem with mem | mem
      · exact absurd (named ▸ own n mem) formed.formed.own
      · have old := has_of_mem mem
        rw [named, hn.new] at old
        cases old
  have new : VersionName (callValued σ st info) info.result :=
    ⟨absent, by rw [h1.rooted.aliases]; exact hn.free, hn.noConst, hn.notRead⟩
  have added := valueTy_added new (callResult σ st info) info.resultTy
  have reads : FormsProof.KeepsNames
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy)
      (callReadMap σ st info).1 := by
    unfold callReadMap
    dsimp only
    refine FormsProof.keepsNames_folded (fun acc a => ?_) info.refs (_, _)
    obtain ⟨s, m⟩ := acc
    obtain ⟨p, r⟩ := a
    dsimp only
    split
    · exact .refl s
    · split
      · exact FormsProof.keepsNames_mapSelections _ _ _ _ _ _ _ _
      · exact FormsProof.keepsNames_mapAlternatives _ _ _ _ _
  have stated : FormsProof.KeepsNames (callReadMap σ st info).1 (callContinuation σ st info) := by
    unfold callContinuation
    dsimp only
    refine FormsProof.KeepsNames.trans (FormsProof.keepsNames_foldl (fun s a => ?_) _ _)
      (FormsProof.keepsNames_foldl (fun s a => ?_) _ _)
    · obtain ⟨e, k⟩ := a
      exact FormsProof.keepsNames_addWritten _ _ _ _ _ _ _ _
    · obtain ⟨c, k⟩ := a
      exact FormsProof.keepsNames_addMapped _ _ _ _ _ _
  exact Keeps.value ⟨facts.1.adds.kept, stated⟩ (Keeps.value ⟨h2.2.quiet.adds.kept, reads⟩ added)

end Kernel.DescribeProof.RootTypes
