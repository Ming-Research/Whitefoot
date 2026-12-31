module

public import Whitefoot.DescribeProof.EntryFrame
public import Whitefoot.StateProof.MeasuredArrival

/-!
# From the contract's history to the caller's history

The batch for a return reads the contract frame. Only after the batch
has supplied the result and clause inputs can the caller resume. Its
region versions use the same captures and the same returned store in
both views. No reference validity is transported here.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ}
  {a b : ArrivalAt σ} {v w : SValuation} {prior : SValuation → Prop}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

theorem CallInputs.withHistory (inputs : CallInputs st info b w) (history : σ.History) :
    CallInputs st info { b with history } w := by
  intro n mem fresh old before src row kind
  exact inputs n mem fresh old before src row kind

theorem FromCall.withHistory {held : Held} (fromCall : FromCall st info a b held prior w)
    (history : σ.History) : FromCall st info a { b with history } held prior w :=
  ⟨fromCall.1, fromCall.2.1, fromCall.2.2.withHistory history⟩

namespace DescribeProof.Returns

open StateProof.Extend

/-- Apply ordinary continuation coverage to the contract view. The
valuation, including the result and all supplied reads, is unchanged
when the actual history is restored before the following acts. -/
theorem resume_covered (calls : CallContinuationCovered) (laws : StateLaws σ)
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (input : prior v) (cover : CoversUnder σ st a v) (history : σ.History)
    (done : CallReturned σ st info v a { b with history } params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store history)) :
    ∃ w, FromCall st info a b result.held prior w ∧
      CoversUnder σ (callContinuation σ st info) b w ∧ KeepsInputs st v w := by
  obtain ⟨w, cov, keep, value, inputs⟩ :=
    calls σ st info a { b with history } v params result laws wf formed cover done args res posts invs
  have next := (callContinuation_wf laws (wellFormed_iff.mp wf) formed).2
  have supplied : FromCall st info a { b with history } result.held prior w :=
    ⟨⟨v, input, cover, keep⟩, value, inputs⟩
  exact ⟨w, supplied.withHistory b.history, EntryFrame.covers_history next.wellFormed cov b.history, keep⟩

end DescribeProof.Returns

namespace StateProof.Measured

/-- Keep the supply at the history that furnished its clause batch.
The measures and carried facts at the next act use the real history. -/
theorem returned_to (h : Measured st a prior v) (laws : StateLaws σ)
    (formed : info.formedIn st = true) (b : ArrivalAt σ) (history : σ.History)
    (done : CallReturned σ st info v a { b with history } params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store history)) :
    ∃ w, ReturnSupply st info a { b with history } params result v w ∧
      Measured (callContinuation σ st info) b (FromCall st info a b result.held prior) w ∧ KeepsInputs st v w := by
  obtain ⟨u, supply, measured, keep⟩ := h.returned laws formed done args res posts invs
  have cover := EntryFrame.covers_history measured.wf.wellFormed measured.covered b.history
  exact ⟨u, supply, measured.advance measured.wf (fun _ mem => mem) rfl (fun _ _ => rfl) rfl
    (fun _ _ _ _ => rfl) (measured.input.withHistory b.history) cover measured.typed, keep⟩

end StateProof.Measured
end Kernel
