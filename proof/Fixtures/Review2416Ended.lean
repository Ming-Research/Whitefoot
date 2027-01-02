import Whitefoot.StateCode

namespace Review2416Spare

open Kernel

/-- At the intermediate cut a reference whose one holder has ended is valid under no valuation. -/
theorem ended_reference {σ : StateSetting} {p : Place} {st : State σ} {ref name ver : String} {a : ArrivalAt σ}
    (only : st.holdersOf ref = [(name, ver)])
    (bound : st.temporaryReference (st.canon ref) = false)
    (placed : a.place name = some p)
    (ended : σ.refValid a.history p.root = false) (v : SValuation) : referenceValid st a v ref ≠ true := by
  intro valid
  simp only [referenceValid, bound, Bool.false_and, Bool.or_false] at valid
  obtain ⟨r, mem, q, found, live, _⟩ := heldReferenceValid_source valid (by simp [only])
  rw [only, List.mem_singleton] at mem
  subst r
  cases Option.some.inj (placed.symm.trans found)
  exact Bool.noConfusion (ended.symm.trans live)

/-- A run can start with a write through the ended reference only as the second write of an
exchange whose two reads and first write led to this very cut. One covered input suffices,
also where the run records a known output or supplies fresh values for the next act. -/
theorem ended_suffix {σ : StateSetting} {p : Place} {st : State σ} {ref name ver : String}
    {a : ArrivalAt σ} {prior : SValuation → Prop} {v : SValuation}
    (only : st.holdersOf ref = [(name, ver)])
    (bound : st.temporaryReference (st.canon ref) = false)
    (placed : a.place name = some p) (ended : σ.refValid a.history p.root = false)
    (input : prior v) (covered : CoversUnder σ st a v)
    (path : SPath) (saved version : String) (rest : List (Act σ)) (b : ArrivalAt σ) (out : SValuation → Prop)
    (run : ActsTaken σ st (.through ref path (.value saved) version :: rest) a b prior out) :
    ∃ s : ExchangeOrigin.Site σ, st = s.written ∧ .through ref path (.value saved) version = s.last ∧
      Nonempty (ExchangeOrigin.Pending s a prior) := by
  have split : ∀ {b : ArrivalAt σ},
      ExchangeOrigin.Permit st (.through ref path (.value saved) version) a b prior →
      ∃ s : ExchangeOrigin.Site σ, st = s.written ∧ .through ref path (.value saved) version = s.last ∧
        Nonempty (ExchangeOrigin.Pending s a prior) := by
    intro b permit
    rcases permit.pending with valid | ⟨s, cut, last, pending, _⟩
    · exact (ended_reference only bound placed ended v (valid v input covered).1).elim
    · exact ⟨s, cut, last, pending⟩
  cases run with
  | @cons _ _ _ _ _ _ _ _ permit _ _ => exact split permit
  | @known _ _ _ _ _ _ _ _ _ _ permit _ _ _ => exact split permit

#print axioms ended_suffix

end Review2416Spare
