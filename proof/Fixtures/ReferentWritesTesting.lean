import Whitefoot.DescribeProof.ReferentVersions.Occupied
import Whitefoot.DescribeProof.ReferentVersions.CallValidity

/-! # Occupied writes and fixed parameters across calls (#2263) -/

namespace ReferentWritesTesting

open Kernel Kernel.ReferentVersions

example : EndedStayEnded := endedStayEnded
-- The conditional provider cannot discharge the open universal claim.
example : StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → EveryDescribed fun R src env start m prior =>
      R.NoLengthReferences src → R.NoEntrySelections src → ThroughWritesFilled R src env start m prior :=
  writtenReferentsThere_of

example (provider : WrittenReferentsThere) : WrittenReferentsThere := by
  fail_if_success exact writtenReferentsThere_of
  exact provider

#print axioms Kernel.ReferentVersions.endedStayEnded
#print axioms Kernel.writtenReferentsThere_of

end ReferentWritesTesting
