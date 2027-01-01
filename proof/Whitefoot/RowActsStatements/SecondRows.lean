module

public import Whitefoot.RowActsStatements.ArgumentBorrows
public import Whitefoot.RowActsStatements.Forms

/-!
# The second rows of the group that takes values (#2124)

A statement that moves a part of an owner has a second row, which runs the
statement over the values its first row held (`afterPartMove`). The points of
such rows in the group `.taking` are proved with those of the returns, which
have a second row of the same shape. A later stage of a returned list has a
phase of its own (`listStage?`), and is none of these points.
-/

@[expose] public section


namespace Kernel

/-- `goes`, `ends` and `stops` of `GroupTakesEdges .taking` at the second row
of a part move. -/
structure SecondRowsTakeEdges (R : Reader) (src : SourceProgram) (env : Env)
    (start : EntryStart) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point →
    R.rowGroup src f.point = .taking → f.point.phase = afterPartMove →
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.ended = none → NoneTaken m1 →
      m1.strand? s = some st1 → st1.goesOn = some g → g.act = f.act →
      ∀ strand store events c, m.strand? s = some strand →
        execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
        match c with
        | .scopeExit names rel _ =>
          let gone := names.map (Root.binding f.act)
          R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach store events gone rel) gone
        | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view []
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → R.InSource src f.point →
    R.rowGroup src f.point = .taking → f.point.phase = afterPartMove →
    m.strand? s = some st → f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s f st why, Ready m s f → R.InSource src f.point →
    R.rowGroup src f.point = .taking → f.point.phase = afterPartMove →
    m.strand? s = some st → execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
    stuckOwner why = some .operations → R.SiteReached src

/-- The second rows of the group take the acts of their edges, from what the
group itself is proved from (`GroupReachesEdges`) and the borrows before a
stopped argument. The rest of the group is proved from this (#2122). -/
def SecondRowsReachEdges : Prop :=
  ArgumentBorrowsPresent →
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed SecondRowsTakeEdges

end Kernel
