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
not [OWN-7]. A path of chapter 9 names the cover by its unknown descendant
(`RStep.below`), and EFF-5 refuses a call that passes it beside
`x.next.value`, which it admits of the path `x.value`. -/

/-- `x.next.value`, fields 1 and 0. -/
def deeper : RPlace T := at_ "x" [.field 1, .field 0]

#guard judge cells (fun _ => false) (at_ "x" [.field 0]) deeper == .disjoint
#guard judgeLoc cells (fun _ => false) (.cover (B "x") (0, "p") [.field 0] false) (.path deeper) == .overlap

/-- `f(p, &x.next.value)`, where `f` writes through its first parameter and
reads through its second; `p`'s steps below `x` are `steps`. -/
def besideNext (steps : List RStep) : Option Eff5Fail :=
  eff5Check (Probe.Calls.overlapAt [])
    (Probe.Calls.bnd [Probe.Calls.refP "a", Probe.Calls.refP "b"]
      [Probe.Calls.ent .reads "b" [], Probe.Calls.ent .writes "a" []])
    { callee := "f", args := [.ref [Probe.Calls.loc "x" steps],
        .ref [Probe.Calls.loc "x" [.field "count", .field "value"]]] }

#guard (besideNext [.field "value"]).isNone
#guard (besideNext [.below 0 "p", .field "value"]).isSome

/-- `f(p.a, p.b)`, both projections of one loop-carried `p`, and of two whose
targets are unrelated. -/
def besideSuffix (target : String) (field : String) : Option Eff5Fail :=
  eff5Check (Probe.Calls.overlapAt [])
    (Probe.Calls.bnd [Probe.Calls.refP "a", Probe.Calls.refP "b"]
      [Probe.Calls.ent .reads "b" [], Probe.Calls.ent .writes "a" []])
    { callee := "f", args := [.ref [Probe.Calls.loc "x" [.below 0 "p", .field "value"]],
        .ref [Probe.Calls.loc "x" [.below 0 target, .field field]]] }

#guard (besideSuffix "p" "count").isNone
#guard (besideSuffix "p" "value").isSome
#guard (besideSuffix "q" "count").isSome

/-- Whether steps appended to a path are appended to its location, as
`OverlapAt.Appends` asks of a resolver. -/
def appended (steps more : List RStep) : Bool :=
  let o := Probe.Calls.overlapAt []
  o.resolve (Probe.Calls.loc "x" (steps ++ more)) ==
    (o.resolve (Probe.Calls.loc "x" steps)).map (·.extend (more.map Probe.Calls.stepOf))

#guard appended [.field "count"] [.field "value"]
#guard appended [.below 0 "p", .field "count"] [.field "value"]
-- An unknown descendant is no such step: it makes a path a summary.
#guard !appended [.field "count"] [.below 0 "p"]

/-! The machine's places of two projections of one target are the two fields
of the target the frame holds, not fields of the known prefix. -/

/-- The target of `p`: `x`'s `next`. -/
def target : Nat × String → Option Sel :=
  fun t => if t == (0, "p") then some (.one ⟨.binding ([], 0) "x", [1]⟩) else none

def coverPlaces (field : String) : List Place :=
  (Probe.Calls.overlapAt []).places (fun _ => 0) { roots := [], acts := [([], 0)] } ([], 0) target
    (Probe.Calls.loc "x" [.below 0 "p", .field field])

#guard coverPlaces "value" == [⟨.binding ([], 0) "x", [1, 0]⟩]
#guard coverPlaces "count" == [⟨.binding ([], 0) "x", [1, 1]⟩]

/-- No type supplies an unknown descendant, so no row names one [EFF-1]. -/
def rowOfCover : Option Eff1Fail :=
  eff1Check [Probe.Calls.refP "a"] [Probe.Calls.ent .writes "a" [.below 0 "p"]]
#guard rowOfCover.isSome

-- An access below a target contributes the known prefix [EFF-2].
#guard project [] ⟨true, ⟨.refParam "a", [.field "value", .below 0 "p", .field "count"]⟩⟩ ==
  some ⟨true, ⟨.refParam "a", [.field "value"]⟩⟩

/-! ## Several results

`fn split(n: u64) -> (kept: u64, spare: u64)`: chapter 9's boundary has both
results [FN-1], chapter 7's body records at most one, so no body agrees with
the boundary and `signaturesAgree` holds of no program that has the
function. -/

/-- The boundary of `split`. -/
def splitCallee : Boundary Probe.Calls.FTy Probe.Calls.Clause :=
  Probe.Calls.bnd [Probe.Calls.valP "n"] [] (results := [.u64, .u64])

theorem noBodyOfSplit (b : Body Probe.Calls.FTy) : splitCallee.results ≠ b.result.toList := by
  cases b.result <;> simp [splitCallee, Probe.Calls.bnd]

/-! ## The invariants a parameter's type carries

`helper(part: &w^[0_u64..2_u64], other: &w^[1_u64])`, where `helper` writes
`other.value` and the element type's invariant bounds `value`. The draft
counts the invariant among the contract's reads, the bound position widened to
the whole run [EFF-5, INV-2], and refuses the call. Chapter 9's comparison
reads the written clauses alone and accepts it. It refuses the call once the
same relation is written as a range clause of a requirement. -/

/-- `forall k in 0..n: part[k].value == 0`, for the invariant's reads. -/
def carriedAsClause : RelClause :=
  RelClause.ofRequires Probe.Calls.emptyBlock ["n"]
    (.range { name := "bounded", binders := [{ var := "k", lo := .lit 64 false 0, hi := .name "n" }], guards := [],
              concl := [.cmp .eq (.field (.index (.name "part") (.name "k")) "value") (.lit 64 false 0)] })

def besideElement (requires : List RelClause) : Option Eff5Fail :=
  eff5Check (Probe.Calls.overlapAt [])
    ({ params := [Probe.Calls.refP "part", Probe.Calls.refP "other"], results := [],
       row := [Probe.Calls.ent .writes "other" [.field "value"]], waits := false, requires, ensures := [],
       supplied := false } : Boundary Probe.Calls.FTy RelClause)
    { callee := "helper", args := [.ref [Probe.Calls.loc "x" [.range "a" "b"]],
        .ref [Probe.Calls.loc "x" [.index "c"]]] }

#guard (besideElement []).isNone
#guard (besideElement [carriedAsClause]).isSome

end TwoViews
