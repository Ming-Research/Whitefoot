module

public import Whitefoot.RowActsStatements.Forms

/-!
# A stop in the target of an assignment whose value a call made in place gives (#2122)

An assignment evaluates its right side, then the subscripts of its target
[SET-1]. Where the right side is a call made in place, the acts of the target
are after the call in the symbolic code, from the state the call leaves.
`Reader.SiteReached` speaks of acts from the state at a point, so it names no
stop there. The statement here covers these rows, for the groups of
`FormsReachEdges` whose assignments may be such: the first row of an
assignment and the second row of one that moves a part, so it names no phase.

The program is accepted and the state at the arrival holds (`DescribePremises`,
`Reader.Described`), so the derivation judged the subscript's bound in the state
after the call. The conclusion is then reached with no stop at all, once that
state holds at the store the call left. #2259 proves it from the parts of
`DescribeProof/InPlaceCalls.lean` and `DescribeProof/InPlaceReturns.lean`
(#1995) that need the call's value alone. A row that stops after the call
completes no row, so nothing said of a completed row applies to it.
-/

@[expose] public section


namespace Kernel

/-- An assignment's row that stops for an operation after the call its right side
makes in place has reached a site. -/
def InPlaceTargetsReach (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) →
    ∀ s f strand fn stmt scope fuel callee targs store events r why,
      Ready m s f → R.InSource src f.point → m.strand? s = some strand →
      (R.source src).fn? f.point.fn = some fn →
      statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel) → stmt.prod = "set_stmt" →
      CalledInPlace R src m s f callee targs store events r →
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src

/-- `InPlaceTargetsReach`, from what the groups of `FormsReachEdges` are proved
from. -/
def InPlaceTargetsReachSites : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed InPlaceTargetsReach

end Kernel
