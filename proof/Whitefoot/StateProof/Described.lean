import Whitefoot.StateStatements

/-!
# A symbolic code that describes the machine covers its ready strands

`DescribedRunsCovered`: where a symbolic code describes a program's code
(`Describes`), each ready strand of each machine of each execution is
reached by a symbolic run at its point. `StepStaysCovered` covers every
arrival a symbolic run reaches by the state its point holds, so the state
covers the strand (`CoveredRuns`). The proof only composes the two
statements; it reads neither's proof. `JoinBoundsAtArrivals` keeps what the
same composition gives of the joins' bounds and carried forms.
-/

namespace Kernel

theorem describedRunsCovered : DescribedRunsCovered := by
  intro C P C' P' σ _ _ _ _ _ _ sym code env derives hist joinOf preds opens referent pointOf
    hstep laws sound headers formed desc ms ex x hx
  obtain ⟨inputs, run⟩ := desc ms ex x hx
  obtain ⟨st, v, hst, _, hcov, _⟩ := hstep σ sym derives (pointOf x.1) x.2 inputs laws sound headers formed run
  exact ⟨st, hst, ⟨v, hcov⟩⟩

theorem joinBoundsAtArrivals : JoinBoundsAtArrivals := by
  intro C P C' P' σ _ _ _ _ _ _ sym code env derives hist joinOf preds opens referent pointOf
    hstep laws sound headers formed desc ms ex x hx
  obtain ⟨inputs, run⟩ := desc ms ex x hx
  obtain ⟨st, v, hst, _, hcov, hcar⟩ := hstep σ sym derives (pointOf x.1) x.2 inputs laws sound headers formed run
  exact ⟨st, v, hst, hcov, fun fact hf _ hc hs => (hcov.2.2.2.2 fact hf hc).1 hs, hcar⟩

end Kernel
