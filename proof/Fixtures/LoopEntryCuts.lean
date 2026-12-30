import Whitefoot.DescribeProof.ReferentVersions.HeaderRuns
import Whitefoot.DescribeProof.ReferentVersions.HeaderOrigins
import Whitefoot.DescribeProof.ReferentVersions.HeaderStatements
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

#print axioms headers_of_bare
#print axioms HeaderOrigins.FinalRound.unique
#print axioms HeaderOrigins.located
#print axioms HeaderOrigins.partial_write
#print axioms HeaderOrigins.partial_root
#print axioms HeaderOrigins.no_edge
#print axioms HeaderOrigins.partial_formal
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

open Kernel.StateProof

-- An inactive payload at entry needs no layout hypothesis, including
-- when the two incoming versions have different names.
example {N R : PlaceSet} {o y m x : Owned} {cut : Path}
    (closed : ∀ r s, N r → N (r ++ s))
    (incoming : DiffersAt N R o y) (overlay : DiffersAt N R o m)
    (off : ¬ N (tagsTo (some o) cut)) (agree : y.at? cut = x.at? cut)
    (missing : o.at? cut = none) :
    (m.at? cut = none ∧ x.at? cut = none) ∨ (Kernel.StateProof.Reaches m cut ∧ Kernel.StateProof.Reaches x cut) :=
  unlisted_cut closed incoming overlay off agree (by
    intro b _ found _
    rw [missing] at found
    cases found)

end LoopEntryCuts
