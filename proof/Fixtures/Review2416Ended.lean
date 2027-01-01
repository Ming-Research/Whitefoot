import Whitefoot.StateCode

namespace Review2416Spare

open Kernel

/-- At the intermediate cut no choice of valuation or final store
can make an ordinary indirect write through this ended holder. -/
theorem ended_write {σ : StateSetting} {p : Place} {st : State σ} {ref name ver : String} {a : ArrivalAt σ}
    (only : st.holdersOf ref = [(name, ver)])
    (bound : st.temporaryReference (st.canon ref) = false)
    (placed : a.place name = some p)
    (ended : σ.refValid a.history p.root = false)
    (v : SValuation) (b : ArrivalAt σ) (path : SPath) (saved version : String) :
    ¬ ActTaken σ st v a b (.through ref path (.value saved) version) := by
  rintro ⟨_, _, _, _, _, _, valid, _⟩
  simp only [referenceValid, bound, Bool.false_and, Bool.or_false] at valid
  obtain ⟨r, mem, q, found, live, _⟩ := heldReferenceValid_source valid (by simp [only])
  rw [only, List.mem_singleton] at mem
  subst r
  cases Option.some.inj (placed.symm.trans found)
  exact Bool.noConfusion (ended.symm.trans live)

/-- An ordinary write cannot start even the suffix split off after the first
write. One covered input suffices, including when the run records a known
output or supplies fresh values for the next act. -/
theorem ended_suffix {σ : StateSetting} {p : Place} {st : State σ} {ref name ver : String}
    {a : ArrivalAt σ} {prior : SValuation → Prop} {v : SValuation}
    (only : st.holdersOf ref = [(name, ver)])
    (bound : st.temporaryReference (st.canon ref) = false)
    (placed : a.place name = some p) (ended : σ.refValid a.history p.root = false)
    (input : prior v) (covered : CoversUnder σ st a v)
    (path : SPath) (saved version : String) (rest : List (Act σ)) (b : ArrivalAt σ) (out : SValuation → Prop) :
    ¬ ActsTaken σ st (.through ref path (.value saved) version :: rest) a b prior out := by
  intro taken
  cases taken with
  | cons _ _ _ _ _ _ _ _ here _ =>
    obtain ⟨_, _, act⟩ := here v input covered
    exact ended_write only bound placed ended _ _ path saved version act
  | known _ _ _ _ _ _ _ _ _ _ _ here _ =>
    obtain ⟨_, _, act, _⟩ := here v input covered
    exact ended_write only bound placed ended _ _ path saved version act

#print axioms ended_suffix

end Review2416Spare
