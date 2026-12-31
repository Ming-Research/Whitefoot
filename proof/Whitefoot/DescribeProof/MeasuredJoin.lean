module

public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.MeasuredArrival
public import Whitefoot.DescribeProof.TransferShapes

/-! # A source join after the actual predecessor's acts -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof JoinStages

variable {σ : StateSetting}

/-- An input keeps the facts and the carried forms of the fork. -/
theorem fork_kept {j : String} {fork st : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (mem : st ∈ inputs) :
    fork.facts ⊆ st.facts ∧ fork.carried ⊆ st.carried := by
  simp only [joinFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,all⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := formed
  have kept := List.all_eq_true.1 all st mem
  simp only [Bool.and_eq_true] at kept
  constructor
  · intro f hf
    obtain ⟨g,hg,eq⟩ := List.any_eq_true.1 (List.all_eq_true.1 kept.1.1 f hf)
    rw [fact_same_eq f g eq]
    exact hg
  · rintro ⟨id,r⟩ hc
    obtain ⟨⟨name,t⟩,ht,eq⟩ := List.any_eq_true.1 (List.all_eq_true.1 kept.1.2 _ hc)
    have same : id = name ∧ r = t :=
      ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).1, rel_same_eq _ _ (Bool.and_eq_true_iff.mp eq).2⟩
    rw [same.1,same.2]
    exact ht

variable {R : Reader} {src : SourceProgram} {p q : SPt} {s : State (R.setting src)}
  {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop} {v : SValuation}

theorem Measured.sourceJoin (m : Measured s a prior v)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (cells : SourceCells (R.setting src)) (sources : MeasureSources (R.setting src))
    (theory : (R.setting src).theorySup = ObligationProblem.sup (R.setting src).toRelSetting)
    {j : String} {fork : SPt} {inputs : List (SPt × List (Act (R.setting src)))}
    {i : Nat} {acts : List (Act (R.setting src))}
    (edge : SymCode.into (R.symbolic src) q = .join j fork inputs)
    (selected : inputs[i]? = some (p,acts))
    (here : stateAt (R.symbolic src) (R.derives src) p = some s)
    (run : SymRun (R.setting src) (R.symbolic src) (R.derives src) p a prior)
    (taken : ActsTaken (R.setting src) s acts a b prior out) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder (R.setting src) st b y ∧ z = y.atJoin st b j i
    ∃ w raw, ActInputs (R.setting src) s acts a b v w ∧ Measured st b out w ∧
      Measured.ActValues s acts a b prior v w ∧
      transferRule (R.setting src) (R.derives src) (stateAt (R.symbolic src) (R.derives src))
        (SymCode.into (R.symbolic src) q) = some raw ∧
      stateAt (R.symbolic src) (R.derives src) q = some raw.readMeasures ∧
      Measured raw (joinArrival b j i) done (w.atJoin st b j i) ∧
      Measured raw.readMeasures (joinArrival b j i) done (w.atJoin st b j i) ∧
      FormsProof.JoinedContents st raw.readMeasures w (w.atJoin st b j i) ∧
      (∀ r, VersionTyped st w r → VersionTyped raw.readMeasures (w.atJoin st b j i) r) := by
  have forms := acceptedTransfersFormed R src accepts reads laws
  have code := acceptedCodeFormed R src accepts reads
  obtain ⟨ok,fresh⟩ := forms.join _ _ _ _ _ _ _ edge (List.mem_of_getElem? selected) here
  have shape := source_transfer_shape R src reads q
  rw [edge] at shape
  obtain ⟨w,post,trace,values⟩ := m.afterActs laws cells taken ok (shape (p,acts) (List.mem_of_getElem? selected))
  obtain ⟨target,atQ,_⟩ := forms.state _ _ _
    (.join q j fork inputs i p acts s a b prior out edge selected here run taken)
  obtain ⟨_,formed⟩ := (FormsProof.formed_into code atQ).2
  obtain ⟨raw,made,closed⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made code.1 atQ)
  subst target
  refine ⟨w,raw,trace,post,values,made,atQ,?_⟩
  rw [edge] at made formed
  simp only [transferRule] at made
  simp only [Into.formedIn,Bool.and_eq_true] at formed
  split at made
  case h_2 => cases made
  case h_1 fs sts hf hs =>
    rw [Option.some.injEq] at made
    subst raw
    obtain ⟨_,joined⟩ := formed
    rw [hf,hs] at joined
    replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
      sts.all (·.sameRoots (join _ j fs sts))) = true := joined
    have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
    have wfs : ∀ t ∈ sts, t.WellFormed = true := by
      intro t ht
      obtain ⟨⟨point,xs⟩,mem,eq⟩ := FormsProof.mapM_from inputs sts hs t ht
      obtain ⟨u,atU,rfl⟩ := Option.map_eq_some_iff.1 eq
      have wf := Formed.accepted_wellFormed R src accepts reads laws point u atU
      exact (Identities.acts_ok laws xs u wf (forms.join _ _ _ _ _ _ _ edge mem atU).1).2
    obtain ⟨t,eq,place⟩ := FormsProof.mapM_get inputs sts hs i _ selected
    change (stateAt _ _ p).map (·.applyAll acts) = some t at eq
    rw [here,Option.map_some,Option.some.injEq] at eq
    subst t
    obtain ⟨facts,carried⟩ := fork_kept check (List.mem_of_getElem? place)
    obtain ⟨result,_,versions,contents⟩ := post.joined laws cells theory check wfs place fresh facts carried
      (List.all_eq_true.1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).2)
    have more := readMeasures_more laws result.wf
    exact ⟨result,result.close laws sources,contents,fun r hv => (versions r hv).quiet result.wf more.wf more.quiet⟩

end Kernel.StateProof
