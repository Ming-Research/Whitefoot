import Fixtures.Calls
import Fixtures.OwnershipCases

/-!
# Chapter 7's and chapter 9's judgments of one call

Each program is written in both chapters' views. The `#guard`s record where
the two views' judgments of the same call differ, so that a relation of the
views does not take one for the other.
-/

namespace TwoViews

open Kernel OwnFixture

/-! ## Positions of a row

`fn f(v: &Array<u64>, w: &Array<u64>, i: u64, j: u64) reads(w[j]), writes(v[i])`
called as `f(v: &a, w: &a, i: 0, j: 1)`. Chapter 9 compares `a[1]` with
`a[0]`. A row path of chapter 7 ends before a position (`RowStep`), so it
compares `a` with `a`. -/

/-- The call in chapter 7's view. -/
def positions : Lowered := { prog := [{
    locals := [("a", "Array<u64>", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (full [u 1, u 2, u 3, u 4])))] [1],
      nd [.call 1 [.ref (B "a"), .ref (B "a"), .own (lit (u 0)), .own (lit (u 1))] [B "a"] none false] [2],
      nd [.scopeExit [["a"]]] [3],
      nd [retStatus 0] []] },
  { params := [("v", "Array<u64>", .ref), ("w", "Array<u64>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
    row := [rowReads "w", rowWrites "v"],
    nodes := [nd [retUnit] []] }] }

/-- The callee's boundary in chapter 9's view. -/
def positionsCallee : Boundary Probe.Calls.FTy Probe.Calls.Clause :=
  Probe.Calls.bnd [Probe.Calls.refP "v", Probe.Calls.refP "w", Probe.Calls.valP "i", Probe.Calls.valP "j"]
    [Probe.Calls.ent .reads "w" [.index "j"], Probe.Calls.ent .writes "v" [.index "i"]]

/-- The call in chapter 9's view, its literals `0` and `1` named `a` and `b`. -/
def positionsCall : CallSite :=
  { callee := "f", args := [.ref [Probe.Calls.loc "x"], .ref [Probe.Calls.loc "x"],
      .byValue false none [] "a", .byValue false none [] "b"] }

#guard (eff5Check (Probe.Calls.overlapAt [("a", "b"), ("b", "a")]) positionsCallee positionsCall).isNone
#guard (eff5Check (Probe.Calls.overlapAt []) positionsCallee positionsCall).isSome
#guard accepted cells positions.pr positions.prog && writesFromRows positions.prog
#guard !refArgsApart cells positions.pr positions.prog

/-! ## A reference argument the row does not name

`peek(r: &x.inner, owner: move x)` with an empty row: chapter 9 has one
effect, the consumption of `x`, and no pair. Chapter 7 compares the target
of `r` itself. -/

#guard (eff5Check (Probe.Calls.overlapAt []) (Probe.Calls.bnd [Probe.Calls.refP "r", Probe.Calls.valP "owner"] [])
  { callee := "peek", args := [.ref [Probe.Calls.loc "x" [.field "value"]],
      .byValue true (some (Probe.Calls.loc "x")) [] "x"] }).isNone
#guard (eff5Check (Probe.Calls.overlapAt [])
  (Probe.Calls.bnd [Probe.Calls.refP "r", Probe.Calls.valP "owner"] [Probe.Calls.ent .reads "r" []])
  { callee := "peek", args := [.ref [Probe.Calls.loc "x" [.field "value"]],
      .byValue true (some (Probe.Calls.loc "x")) [] "x"] }).isSome
#guard !programArgsApart cells refThenMove.pr refThenMove.prog

/-! ## A cover resolved to a path

A loop-carried reference may name `x.**`, and a projection of it
`x.**.value`. The path `x.value` is apart from `x.next.value`; the cover is
not [OWN-7]. `OverlapAt.resolve` gives a path only. -/

/-- `x.next.value`, fields 1 and 0. -/
def deeper : RPlace T := at_ "x" [.field 1, .field 0]

#guard judge cells (fun _ => false) (at_ "x" [.field 0]) deeper == .disjoint
#guard judgeLoc cells (fun _ => false) (.cover (B "x") (0, "p") [.field 0]) (.path deeper) == .overlap

end TwoViews
