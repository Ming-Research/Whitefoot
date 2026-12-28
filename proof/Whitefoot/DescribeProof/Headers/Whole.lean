import Whitefoot.HeaderStatements

/-!
# The parts give the statement about joins and headers (part L8, #2020)

`JoinsAndHeaders` from `JoinsAndEntries` and `LoopsGoOn`
(`HeaderStatements.lean`). Of what they take, `HeaderPartsFollow` and
`SavedPlacesNamed` are proved, and `WaysKept`, `ReferencesSelect`, `ReferentsTyped`
and `HeadersLedAlike` are open.
-/

namespace Kernel

theorem joinsAndHeaders_of_parts (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (led : HeadersLedAlike) (named : SavedPlacesNamed) (parts : HeaderPartsFollow) (joins : JoinsAndEntries)
    (loops : LoopsGoOn) : JoinsAndHeaders := by
  intro covered formed typed others rows R w permits src env start received h free m prior so
  have entry := joins covered formed typed others rows (ways covered formed typed) references referents led named R w
    permits src env start received h free m prior so
  have further := loops covered formed typed others rows parts R w permits src env start received h free m prior so
  refine ⟨entry.took, entry.enters, ?_, entry.apart⟩
  intro s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
  obtain ⟨previous, earlier, run, unwritten, binder, counts, took, keeps⟩ :=
    further s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
  exact ⟨previous, earlier, run, unwritten, binder, counts, took, fun v prior covers =>
    ⟨entry.describes s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
      previous earlier run unwritten v prior covers (keeps v prior covers), keeps v prior covers⟩⟩

end Kernel
