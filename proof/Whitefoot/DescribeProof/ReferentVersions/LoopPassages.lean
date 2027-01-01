module

public import Whitefoot.DescribeProof.ReferentVersions.Trace

/-! # Keeping the entering passage across a loop segment (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

variable {σ : StateSetting} {known : List (String × FormalReads)} {used : String → Prop}
  {L M : List (Passage σ)} {e : SPt} {est : State σ} {acts : List (Act σ)}
  {a b c : ArrivalAt σ} {u v : SValuation} {prior out : SValuation → Prop}

/-- At entry the valuation and arrival are those after the entering acts. -/
theorem PassedEntry.enter {ms : List (Machine SourcePt)}
    (mem : (⟨ms, e, a, prior⟩ : Passage σ) ∈ L) (taken : ActsTaken σ est acts a b prior out)
    (given : out u) (cover : CoversUnder σ (est.applyAll acts) b u) :
    PassedEntry known used L e est acts b u :=
  ⟨ms, a, prior, b, out, u, mem, taken, given, cover, fun _ _ => rfl, fun _ _ _ _ h => h⟩

/-- The next passage may have several valuations. Carry just the chosen
predecessor and keep the original witness in the longer trace. -/
theorem PassedEntry.extend (entry : PassedEntry known used L e est acts b u)
    (sub : L ⊆ M) (keep : KeepsInputs (est.applyAll acts) u v) (back : Back known used b c) :
    PassedEntry known used M e est acts c v := by
  obtain ⟨ms, start, inputs, arrival, after, initial, mem, taken, given, cover, kept, earlier⟩ := entry
  exact ⟨ms, start, inputs, arrival, after, initial, sub mem, taken, given, cover,
    fun n hn => (kept n hn).trans (keep n hn), earlier.trans back⟩

end Kernel.ReferentVersions
