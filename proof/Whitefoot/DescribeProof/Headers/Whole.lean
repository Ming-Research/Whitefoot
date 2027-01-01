module

public import Whitefoot.DescribeProof.Runs
public import Whitefoot.HeaderStatements

/-!
# The parts give the statement about joins and headers (part L8, #2020)

`JoinsAndHeaders` from `JoinsAndEntries` and `LoopsGoOn`
(`HeaderStatements.lean`): the arrival a further iteration comes from is the
visit of a stretch of the run since the header. Of what they take,
`HeaderPartsFollow` is proved. `ReferencesSelect` and `ReferentsTyped` are
proved of a program with table preservation at calls, and `SavedPlacesNamed`
of one that has `Reader.NoEntrySelections` too. Their unrestricted statements remain open,
as do `WaysKept` and `HeadersLedAlike`.
-/

@[expose] public section


namespace Kernel

/-- Combine the arrival and iteration evidence at the same history. -/
theorem joinsTake_of {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (entry : JoinsEnter R src m prior) (further : IterationKeeps R src m prior) : JoinsTake R src m prior := by
  refine ⟨entry.took, entry.enters, ?_, entry.apart⟩
  intro s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
  obtain ⟨⟨visited, previous, earlier, since⟩, each⟩ :=
    further s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
  obtain ⟨unwritten, binder, counts, took, keeps⟩ := each visited previous earlier since
  have run := DescribeProof.traced_run (DescribeProof.since_visit since)
  exact ⟨previous, earlier, run, unwritten, binder, counts, took, fun v prior covers =>
    ⟨entry.describes s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
      previous earlier run unwritten v prior covers (keeps v prior covers), keeps v prior covers⟩⟩

theorem joinsAndHeaders_of_parts (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (led : HeadersLedAlike) (named : SavedPlacesNamed) (parts : HeaderPartsFollow) (joins : JoinsAndEntries)
    (loops : LoopsGoOn) : JoinsAndHeaders := by
  intro covered formed typed others rows R w permits src env start received h free m prior so
  have entry := joins covered formed typed others rows (ways covered formed typed) references referents led named R w
    permits src env start received h free m prior so
  have further := loops covered formed typed others rows parts R w permits src env start received h free m prior so
  exact joinsTake_of entry further

end Kernel
