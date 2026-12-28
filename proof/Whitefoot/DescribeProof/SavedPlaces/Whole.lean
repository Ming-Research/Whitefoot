import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
import Whitefoot.DescribeProof.SavedPlaces.Steps

/-!
# The places a loop's header saved are named [STATE-5]

The invariant along a run is carried from the entry of an activation through its
steps and returns. What it says of the input to a header gives both visits.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof HeldReferences

theorem savedPlacesNamed_of (windows : EveryDescribed fun R src _ _ _ _ => WindowNames R src)
    (growth : EveryDescribed fun R src _ _ m prior => GrowthInputs R src (m :: prior)) : SavedPlacesNamed := by
  intro covered formed _ ways _ R w permits src env start received h free m prior so
  have know := FormalsApart.runsKnown covered formed h
  have accepts := h.accepts
  have way := ways R w permits src env start received h free m prior so
  have wide := windows R w permits src env start received h free m prior so
  have grown := growth R w permits src env start received h free m prior so
  have types := typed_steps know accepts
  have validity := returning_validity h covered formed free so.execution
  have resume := returning_empty_tags h covered formed free so.execution
  have returns := return_points (P := True) h covered formed free so.execution way (fun _ => types) validity
  have live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True) := fun s act =>
    run_points h free (EntryRows.noTransfer_before h covered free so) so.execution know way (fun _ => types) returns s act
  exact visits h covered (inputs_named know accepts way types (names_step know accepts) validity resume wide grown live) grown

end Kernel.DescribeProof.SavedPlaces
