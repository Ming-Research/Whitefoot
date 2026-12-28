import Whitefoot.DescribeProof.MeasurePrefixes

/-! # The next raw read after the acts taken -/

namespace Kernel.StateProof

open ReferentVersions Writes

variable {σ : StateSetting} {st : State σ} {v u : SValuation} {a b : ArrivalAt σ}
  {row : List RowEntry} {id : ActId}

/-- The demand identifies a current read. The same witness covers
the raw point and types its value even before measure closure. -/
theorem acts_plain_read {acts : List (Act σ)} {prior out : SValuation → Prop}
    (laws : StateLaws σ) (taken : ActsTaken σ st acts a b prior out)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (input : prior v) (cover : CoversUnder σ st a v)
    (start : ValuesUnder row st a prior) (support : ActsSupport row id st acts a prior) :
    let raw := st.applyAll acts
    ∃ w, out w ∧ KeepsInputs st v w ∧ ActInputs σ st acts a b v w ∧ CoversUnder σ raw b w ∧
      ∀ p, Extend.PlainlyRead raw p → ∀ n ∈ raw.nodes, n.name = p.1 →
      ∀ r ver ty path, raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path p.1 → ∀ x, contentIn (evalAll σ w raw) n.name = some (.owned x) →
        σ.typed x n.ty = true := by
  obtain ⟨w, done, kept, steps, well, raw, _, _, bases⟩ :=
    acts_version_inputs laws taken wf formed input cover start support
  refine ⟨w, done, kept, steps, raw, ?_⟩
  intro p _ n member name r ver ty path root type plain read x content
  rw [← name] at read
  exact raw_measure_read laws well bases root type plain member read content

end Kernel.StateProof
