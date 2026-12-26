import Fixtures.ViewsAgree

/-!
# A guard that reads a reference parameter, in both views

The reads of an atomic statement's guard are made at the statement and are
none of its node's accesses, yet EFF-2 asks that the row cover them, so both
views must have them [SHARE-2]. No other program of `Fixtures/ViewsAgree.lean`
or `Fixtures/ViewsCases.lean` has an atomic statement.
-/

namespace ViewsFixture

open Kernel OwnFixture
open Probe.Calls (Clause ent)

/-- `raise(cell: move c, on: &flag)`, whose row is `reads(on)` and whose body
sets the state once the state and `on^` allow. `seen` is what chapter 9's view
says the statement reads through its parameters. -/
def guardedBy (seen : List PathAccess) : Both where
  low := { prog := [{
      locals := [("c", "Shared", .own), ("flag", "bool", .own)],
      nodes := [
        nd [.share "c" (.leaf (lit (u 0))) "u64"] [1],
        nd [.init "flag" (.leaf (lit (bool true)))] [2],
        nd [.call 1 [.own (mv (B "c")), .ref (B "flag")] [] none false] [3],
        nd [.scopeExit [["c", "flag"]]] [4],
        nd [retStatus 0] []] },
      { params := [("cell", "Shared", .own), ("on", "bool", .ref)], locals := [("v", "u64", .ref)],
        row := [rowReads "on"],
        nodes := [
          nd [.atomicBegin "v" (B "cell") { guard := [via "v", via "on"] }] [1],
          nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [2],
          nd [.atomicEnd "v"] [3],
          nd [.scopeExit [["v"]]] [4],
          nd [.scopeExit [["cell"]]] [5],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [moveArg (own "c"), .ref [own "flag"]], [3], []), step 4, done],
    fn 1 (bnd [valP "cell" "Shared", refP "on" "bool"] [ent .reads "on" []])
      [step 1 seen, step 2, step 3, step 4, step 5, done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]

#eval expectNone "a guard's read in both views" (guardedBy [rd (par "on")]).failures

#eval expectNone "the clause that refuses a guard's read left out"
  (if (guardedBy []).refusedBy == ["accesses"] then [] else (guardedBy []).refusedBy ++ ["no refusal by it alone"])

end ViewsFixture
