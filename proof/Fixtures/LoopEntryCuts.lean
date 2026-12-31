import Whitefoot.DescribeProof.ReferentVersions.HeaderRuns
import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations
import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
import Whitefoot.DescribeProof.ReferentVersions.OverlayAt
import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.LoopEntries
import Whitefoot.DescribeProof.ReferentVersions.SpotsKept
import Whitefoot.DescribeProof.ReferentVersions.ArgumentSpots
import Whitefoot.DescribeProof.ReferentVersions.SpotsRuns

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel Kernel.ReferentVersions

example : EveryRun fun R src s id fn _ known used history =>
    R.NoLengthReferences src → R.NoEntrySelections src →
    LoopEntryPassed R src s id fn known used history :=
  loopsPassTheirEntry_of

example : EveryRun fun R src s id fn row known used history =>
    HeadersStored R src s id fn row known used history → HeadersUnderCuts R src s id fn row known used history :=
  headers_of_stored

example : LoopHeadersUnderCuts := loopHeadersUnderCuts

#print axioms loopHeadersUnderCuts
#print axioms headers_of_stored
#print axioms Edit.spots
#print axioms states_parented
#print axioms argument_spot
#print axioms call_led
#print axioms spots_returned
#print axioms return_spots
#print axioms traced_spots
#print axioms TypedWord.idle
#print axioms windows_after
#print axioms over_passed
#print axioms PassedEntry.enter
#print axioms PassedEntry.extend

#print axioms LoopBack.passed
#print axioms loopsPassTheirEntry_of

#print axioms CutAt.lands
#print axioms overlay_changes
#print axioms overlay_at
#print axioms declared_overlay
#print axioms HeaderCuts.of_declared
#print axioms listed_entry
#print axioms listed_above
#print axioms FnRow.parts_declared
#print axioms kept_declared
#print axioms FnRow.listed_declared

-- A declared field covers the elements below it, also where the element
-- is known only by a prefix. A declaration deeper than the listed place
-- covers nothing, and neither does one that needs a position.
example : PathAbove [.field "slots"] { path := [.field "slots", .index "*"] } :=
  ⟨by simp, [.index "*"], rfl⟩

example : PathAbove [.field "slots"] { path := [], above := some [.field "slots", .field "left"] } :=
  ⟨by simp, [.field "left"], rfl⟩

example : ¬ PathAbove [.field "pair", .field "left"] { path := [.field "pair"] } := fun path =>
  absurd path.above.length_le (by simp [ChangedPlace.known])

example : ¬ PathAbove [.index "i"] { path := [.index "*"] } := fun path =>
  path.static "i" List.mem_cons_self

end LoopEntryCuts
