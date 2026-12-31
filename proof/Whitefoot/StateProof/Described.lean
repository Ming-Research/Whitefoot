module

public import Whitefoot.StateStatements

/-!
# A symbolic code that describes the machine covers its ready strands

`DescribedRunsCovered`: where a symbolic code describes an execution
(`ArrivalsDescribedIn`), each ready strand of each machine of it is
reached by a symbolic run at its point. `StepStaysCovered` covers every
arrival a symbolic run reaches by the state its point holds, so the state
covers the strand (`ArrivalsCoveredIn`). The proof only composes the two
statements; it reads neither's proof. `JoinBoundsAtArrivals` keeps what the
same composition gives of the joins' bounds and carried forms.
-/

@[expose] public section


namespace Kernel

theorem describedRunsCovered : DescribedRunsCovered := by
  intro C P P' σ _ _ _ _ _ sym derives hist joinOf preds opens referent pointOf own
    hstep laws sound headers formed ms desc x hx here
  obtain ⟨inputs, run⟩ := desc x hx here
  obtain ⟨st, v, hst, _, hcov, _⟩ := hstep σ sym derives (pointOf x.1) x.2 inputs laws sound headers formed run
  exact ⟨st, hst, ⟨v, hcov⟩⟩

theorem joinBoundsAtArrivals : JoinBoundsAtArrivals := by
  intro C P P' σ _ _ _ _ _ sym derives hist joinOf preds opens referent pointOf own
    hstep laws sound headers formed ms desc x hx here
  obtain ⟨inputs, run⟩ := desc x hx here
  obtain ⟨st, v, hst, _, hcov, hcar⟩ := hstep σ sym derives (pointOf x.1) x.2 inputs laws sound headers formed run
  exact ⟨st, v, hst, hcov, fun fact hf _ hc hs => (hcov.2.2.2.2 fact hf hc).1 hs, hcar⟩

end Kernel
