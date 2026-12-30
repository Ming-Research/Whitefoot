import Whitefoot.DescribeProof.HeldReferences.ArgumentsHeld
import Whitefoot.DescribeProof.SavedPlaces.Steps

/-!
# The places a loop's header saved are named [STATE-5]

The invariant along a run is carried from the entry of an activation through its
steps and returns. What it says of the input to a header gives both visits.
`SavedPlacesNamed` speaks of every program. It is proved here of a program with
`Reader.NoLengthReferences` and `Reader.NoEntrySelections`, the restrictions
of the held-reference induction (`HeldReferences/Proved.lean`).
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof HeldReferences

/-- What `SavedPlacesNamed` says of a program that neither selects entries
from a map nor borrows a selected count. The run that gives the names gives what each reference selects, so it takes
neither `ReferencesSelect` nor `SourceRootsTyped`. -/
theorem savedPlaces_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays) :
    EveryDescribed fun R src _ _ m prior => R.NoLengthReferences src ∧ R.NoEntrySelections src →
      HeaderVisits R src (HeaderPlaced (R.setting src)) (FurtherPlaced R src) m prior := by
  intro R w permits src env start received h free m prior so plain
  have know := FormalsApart.runsKnown covered formed h.static
  have accepts := h.accepts
  have way := ways R w permits src env start received h free m prior so
  have types := typed_steps know accepts
  have validity := returning_validity h covered formed free so.execution
  have resume := returning_empty_tags h covered formed free so.execution
  have keep := ReturnsKeep.of_ways way
  have sources := arguments_held h covered formed free so.execution
  have returns := return_points (P := True) h covered formed free so.execution keep sources plain (fun _ => types) validity
  have live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True) := fun s act =>
    run_points h free (EntryRows.noTransfer_before (h.lands free so.execution) covered so) so.execution
      know way.enters plain (fun _ => types) returns s act
  exact visits h.static covered (inputs_named know accepts keep sources plain types (names_step know accepts) validity resume live)

end Kernel.DescribeProof.SavedPlaces
