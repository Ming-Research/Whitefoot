module

public import Whitefoot.DescribeProof.WaysKept.Kept
public import Whitefoot.DescribeProof.SavedPlaces.Steps

/-!
# The places a loop's header saved are named [STATE-5]

The invariant along a run is carried from the entry of an activation through its
steps and returns. What it says of the input to a header gives both visits.
`SavedPlacesNamed` speaks of every program. It is proved here given the call table comparisons
and `Reader.NoEntrySelections`, as in the held-reference induction.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof HeldReferences

/-- Along every run of an activation the references are tracked and typed, and
the places its bindings hold are named in the state's versions. -/
theorem runs_saved (covered : StepStaysCovered) (formed : AcceptedCodeFormed) :
    EveryDescribed fun R src _ _ m prior => Kernel.WaysKept.CallTables R src (m :: prior) →
      ActiveCallTables R src (m :: prior) → R.NoEntrySelections src →
      (∀ s act, RunKeeps R src s act (m :: prior) (fun _ => WithNumbers.AtActivation act True)) ∧
        ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => PlacesNamed) := by
  intro R w permits src env start received h free m prior so tables waits plain
  have know := FormalsApart.runsKnown covered formed h.static
  have accepts := h.accepts
  have types := WithNumbers.typed_steps know accepts
  have validity := returning_validity h covered formed free so.execution
  have resume := returning_empty_tags h covered formed free so.execution
  have sources := arguments_held h covered formed free so.execution
  have way := Kernel.WaysKept.keeps_ways h covered formed free tables waits plain so sources
  have returns := WithNumbers.return_points (P := True) h covered formed free so.execution (.of_ways way) sources plain (fun _ => types) validity
  have live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => WithNumbers.AtActivation act True) := fun s act =>
    WithNumbers.run_points h free (EntryRows.noTransfer_before (h.lands free so.execution) covered so) so.execution
      know waits plain (fun _ => types) returns s act
  exact ⟨live, runs_named know accepts way sources plain types (names_step know accepts) validity resume live⟩

/-- What `SavedPlacesNamed` says for references including selected counts.
The run that gives the names gives what each reference selects, so it takes
neither `ReferencesSelect` nor `SourceRootsTyped`. -/
theorem savedPlaces_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed) :
    EveryDescribed fun R src _ _ m prior => Kernel.WaysKept.CallTables R src (m :: prior) →
      ActiveCallTables R src (m :: prior) → R.NoEntrySelections src →
      HeaderVisits R src (HeaderPlaced (R.setting src)) (FurtherPlaced R src) m prior := by
  intro R w permits src env start received h free m prior so tables waits plain
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨live, named⟩ :=
    runs_saved covered formed R w permits src env start received h free m prior so tables waits plain
  exact visits h.static covered (namedInputs_of
    (actsKeep_of know h.accepts plain (WithNumbers.typed_steps know h.accepts) live (names_step know h.accepts)) named)

end Kernel.DescribeProof.SavedPlaces
