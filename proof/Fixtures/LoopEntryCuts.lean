import Whitefoot.DescribeProof.ReferentVersions.HeaderRuns
import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations
import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
import Whitefoot.DescribeProof.ReferentVersions.OverlayAt
import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.LoopEntries

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel Kernel.ReferentVersions

example : EveryRun fun R src s id fn _ known used history =>
    R.NoLengthReferences src → R.NoEntrySelections src →
    LoopEntryPassed R src s id fn known used history :=
  loopsPassTheirEntry_of

example : EveryRun fun R src s id fn row known used history =>
    BareHeaders R src fn row → HeadersUnderCuts R src s id fn row known used history :=
  headers_of_bare

example : EveryRun fun R src s id fn row known used history =>
    HeadersStored R src s id fn row known used history → HeadersUnderCuts R src s id fn row known used history :=
  headers_of_stored

#print axioms headers_of_bare
#print axioms headers_of_stored
#print axioms TypedWord.idle
#print axioms windows_after
#print axioms over_passed
#print axioms PassedEntry.enter
#print axioms PassedEntry.extend

#print axioms LoopBack.passed
#print axioms loopsPassTheirEntry_of

#print axioms AtFormals.unlisted_backedge
#print axioms whole_overlay_cut
#print axioms OverlayParts.of_bare
#print axioms ValueAt.stored_whole
#print axioms AtFormals.stored_whole
#print axioms HeaderCuts.of_parts
#print axioms HeaderCuts.of_bare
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

open Kernel.StateProof

-- An inactive payload at entry needs no layout hypothesis, including
-- when the two incoming versions have different names.
example {N R : PlaceSet} {o y m x : Owned} {cut : Path}
    (closed : ∀ r s, N r → N (r ++ s))
    (incoming : DiffersAt N R o y) (overlay : DiffersAt N R o m)
    (off : ¬ N (tagsTo (some o) cut)) (agree : y.at? cut = x.at? cut)
    (missing : o.at? cut = none) :
    m.at? cut = x.at? cut ∨ (Kernel.StateProof.Reaches m cut ∧ Kernel.StateProof.Reaches x cut) :=
  unlisted_cut closed incoming overlay off agree (by
    intro b _ found _
    rw [missing] at found
    cases found)

end LoopEntryCuts
