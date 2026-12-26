import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.Realizes

/-!
# No strand of a realized program stands at a member's point

A row that begins an overlap site realizes no node (`controlMatches`), so an
execution of an accepted program whose rows realize its bodies
(`RealizesProgram`) begins no site, and each frame of it stands at a point of
the source with no caller (`plainPoints`). There a frame's statement is read in
the frame's own activation (`SourcePt.reading_plain`). It holds only while no
body has a node for a site.
-/

namespace Kernel

/-- A point of the source that is no overlap member's entry or return. -/
def SourcePt.Plain (pt : SourcePt) : Prop := pt.caller = none

namespace PlainPoints

variable {Ty : Type} [DecidableEq Ty] {ty : SourceTyping}

/-- The row that begins an overlap site realizes no node. -/
theorem overlap_unrealized {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store} {act : ActId}
    {before : Nat → Option Store} {frames : List (Frame P)} {store : Store} {events : List RowEvent}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames
      (.ok store events (.overlap members cells next)) = true) : False := by
  unfold stepRealizes stepRealizesAt at h
  split at h
  · cases h
  · rename_i c st0 node _
    simp only [Bool.and_eq_true] at h
    have acts := h.1.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have control := acts.2
    unfold controlMatches at control
    generalize nodeReleases c st0 node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have never : false = true := control
    cases never

/-- Each row a strand of an accepted and realized program runs at a plain
point goes on at plain points. -/
theorem rows_plain {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code) (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val) :
    SourceStops.RowsRunSettled c env SourcePt.Plain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
  intro m s st f store events k run point row
  have plain : f.point.caller = none := point
  obtain ⟨fn, j, _, step, _⟩ := steps m s st f run
  have good : c.code.Good f.point := by
    obtain ⟨reach, _, found, _, _, _, frames⟩ := run
    exact (SourceStops.settled (siteCode_rowsSettle accepts formed follow texts once) reach st
      (List.mem_of_find?_eq_some found)).1 f (by rw [frames]; exact List.mem_cons_self)
  rw [row] at step
  cases site : c.code.siteAt f.point with
  | none =>
    have ends : RowEnds (Control.Settled SourcePt.Plain) RowFine (Code.rowAt c f.point f.act) := by
      show RowEnds (Control.Settled SourcePt.Plain) RowFine (c.code.rowAt f.point f.act)
      simp only [SiteCode.rowAt, site]
      exact RowReasons.sourceRowWith_ends (mk := fun q _ => q) texts (fun _ _ none => none) posInfo plain
        (fun fn info rows => SourceJoins.rows_stand accepts texts once good plain fn info rows) f.act
    exact ends.exec row
  | some at_ =>
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) = siteRow c.code.base.params c.code.base.source at_ f.act := by
      show c.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site, plain]
    rw [begins] at row
    unfold siteRow at row
    repeat' split at row
    all_goals simp only [execRow] at row
    all_goals cases row
    exact (overlap_unrealized step).elim

end PlainPoints

/-- Every frame of a machine of an execution of an accepted and realized program
stands at a point that is no overlap member's. -/
theorem plainPoints {Ty : Type} [DecidableEq Ty] {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code)
    (follow : SitesFollow c.code) (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.caller = none := fun st mem f frame =>
  (SourceStops.settled_of_run (c := c) (G := SourcePt.Plain) c.code.entry_caller
    (PlainPoints.rows_plain accepts formed follow texts once real) reach st mem).1 f frame

end Kernel
