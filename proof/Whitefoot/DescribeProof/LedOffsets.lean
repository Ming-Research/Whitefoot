import Whitefoot.DescribeProof.LedCuts
import Whitefoot.DescribeProof.RootTypes.Code

/-!
# An offset between its evaluation and a direct use (#2191)

An offset may alias a node made before the row. Use the value of the
expression that produced the offset, including when that node is old.
The check of a later subscript needs the earlier offsets to be readable
at that check, even when the rest of the place has yet to be evaluated.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Extend FormsProof DescribeProof

variable {σ : StateSetting} {st : State σ} {done : List (Act σ)} {v : SValuation} {i : String}

structure OffsetAt (st : State σ) (done : List (Act σ)) (v : SValuation) (i : String) : Prop where
  read : (st.applyAll (evaluating [i] done)).readsVal i = true
  typed : ValueTyped (st.applyAll done) v i

/-- Taking a longer prefix through other offsets keeps this name. -/
theorem OffsetAt.readable (offset : OffsetAt st done v i) (laws : StateLaws σ)
    (well : st.WellFormed = true) {pre later : List (Act σ)}
    (split : done = pre ++ later) (formed : st.actsFormed pre = true)
    (miss : ∀ x ∈ later, x.gives i = false) : (st.applyAll pre).readsVal i = true := by
  have read := offset.read
  rw [split, evaluating_done (names := [i]) (done := pre) (future := later) (fun x mem n inside => by
    obtain rfl := List.mem_singleton.1 inside
    exact miss x mem)] at read
  obtain ⟨rest, eq, _⟩ := evaluating_split [i] pre
  rw [eq, actsFormed_append, Bool.and_eq_true] at formed
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 (acts_wellFormed laws well formed.1)) formed.2
  rw [eq, State.applyAll_append, State.readsVal, kept.names.canon (named_of_readsVal read)]
  exact kept.nodes.isVal read

/-- The atom's result is typed at its own cut. Follow the valuation
of the later acts back to that cut, without assuming they are rootless. -/
theorem OffsetAt.of_atom (laws : StateLaws σ) {init rest : List (Act σ)} {last : Act σ}
    (gives : last.gives i = true) (miss : ∀ x ∈ rest, x.gives i = false)
    (well : st.WellFormed = true) (formed : st.actsFormed (init ++ [last] ++ rest) = true)
    (read : (st.applyAll (init ++ [last])).readsVal i = true)
    {rd : ActReads σ} {e : Tree} {t : σ.Ty} (type : rd.exprTy e = some t)
    (node : (st.applyAll (init ++ [last])).tyOf ((st.applyAll (init ++ [last])).canon i) = some t)
    {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ (st.applyAll (init ++ [last])) rest a b prior out)
    (value : ∀ u, prior u → CoversUnder σ (st.applyAll (init ++ [last])) a u →
      ∃ h, StandsFor rd (st.applyAll (init ++ [last])) e i u h)
    (held : out v) (covers : CoversUnder σ (st.applyAll (init ++ [last] ++ rest)) b v) :
    OffsetAt st (init ++ [last] ++ rest) v i := by
  constructor
  · rw [evaluating_append (names := [i]) (init := init) (last := last) (rest := rest)
      (by simp [gives]) (fun x mem n inside => by
      obtain rfl := List.mem_singleton.1 inside
      exact miss x mem)]
    exact read
  rw [actsFormed_append, Bool.and_eq_true] at formed
  rw [State.applyAll_append] at covers ⊢
  have wf := acts_wellFormed laws well formed.1
  obtain ⟨u, input, covered, past⟩ := earlier laws taken wf formed.2 held covers
  obtain ⟨h, content, typed⟩ := value u input covered
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 wf) formed.2
  intro w ty found at_
  rw [kept.names.canon (named_of_readsVal read), ← past.value (has_of_isVal read), content] at found
  rw [kept.names.canon (named_of_readsVal read), kept.nodes.tyOf t node] at at_
  cases found
  cases at_
  exact typed t type

end Kernel.LedAlike
