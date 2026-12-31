module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.DescribeProof.Forms.EdgeRoots

/-! # The parameter of a referent at loop entry (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r : String} {d : FormalReads}

/-- The entering transfer and the signature that gives the parameter. -/
theorem header_formal (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d) :
    (e, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) ∧
    ∃ sig, (R.stateParams src).entry g = some sig ∧ sig.fn = g.name ∧
      ∃ x ty rty, (x, ty, true) ∈ sig.params ∧ (R.setting src).referent ty = some rty ∧
        d = formalReads (R.setting src) sig x := by
  have listed : (e, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    have state : (statesOf (R.symbolic src) (R.derives src)).lookup e = some st := entry
    rw [List.append_nil, ← state]
    exact DescribeProof.Formed.listed_transfer _ _ (.inl ⟨(q, .header e acts h),
      DescribeProof.into_mem into (fun _ _ eq => by cases eq), List.mem_singleton.2 rfl⟩)
  obtain ⟨wf, known⟩ := known_along_static H hg listed name
  have lookup := formal
  rw [KnownReferents.formal_known wf, known] at lookup
  have member := StateProof.mem_of_lookup _ lookup
  obtain ⟨sig, initial, named, _⟩ := H.reads.entry g hg
  have formed := EntryRows.entry_formed H.accepts H.reads hg initial
  have here : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry H.reads hg initial).known
  rw [here] at member
  exact ⟨listed, sig, initial, named, EntryArguments.known_param formed member⟩

end Kernel.ReferentVersions
