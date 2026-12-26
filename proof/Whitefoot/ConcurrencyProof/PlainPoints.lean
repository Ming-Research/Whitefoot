import Whitefoot.ConcurrencyProof.SourceStops
import Whitefoot.Realizes

/-!
# No strand of a realized program stands at a member's point

A row that begins an overlap site realizes no node (`controlMatches`), so an
execution of a program whose rows realize its bodies (`RealizesProgram`) begins
no site, and each frame of it stands at a point of the source with no caller,
or at the point where a counted loop would launch its iterations
(`RowReasons.Bare`). There a frame's statement is read in the frame's own
activation (`plainPoints`). It holds only while no body has a node for a site.
-/

namespace Kernel

namespace PlainPoints

variable {Ty : Type} [DecidableEq Ty]

/-- The row that begins an overlap site realizes no node. -/
theorem overlap_unrealized {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store} {act : ActId}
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

/-- Each row a strand of a realized program runs at such a point goes on at
such points. -/
theorem rows_plain {c : SiteCode} {env : Env} (texts : ReaderTexts c.base.params c.base.source) {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : SourcePt → Option (Nat × Nat)}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val) :
    SourceStops.RowsRunSettled c env (RowReasons.Bare c) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
  intro m s st f store events k run point row
  obtain ⟨fn, j, _, step, _⟩ := steps m s st f run
  rw [row] at step
  cases site : c.siteAt f.point with
  | none =>
    have plain : f.point.caller = none := by
      rcases point with plain | ⟨_, _, _, launched⟩
      · exact plain
      · rw [site] at launched
        cases launched
    have ends : RowEnds (Control.Settled (RowReasons.Bare c)) Fine (Code.rowAt c f.point f.act) := by
      show RowEnds (Control.Settled (RowReasons.Bare c)) Fine (c.rowAt f.point f.act)
      simp only [SiteCode.rowAt, site, plain]
      exact RowReasons.plainRow_ends texts plain f.act
    exact ends.exec row
  | some at_ =>
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) =
        siteRow c.base.params c.base.source at_ f.point f.act := by
      show c.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
    rw [begins] at row
    unfold siteRow at row
    repeat' split at row
    all_goals simp only [execRow] at row
    all_goals cases row
    all_goals exact (overlap_unrealized step).elim

end PlainPoints

/-- Every frame of a machine of an execution of a realized program stands at a
point that is no member's call, so that its statement is read in the frame's
own activation. -/
theorem plainPoints {Ty : Type} [DecidableEq Ty] {c : SiteCode} {env : Env}
    (texts : ReaderTexts c.base.params c.base.source) {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : SourcePt → Option (Nat × Nat)}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act := by
  intro st mem f frame
  have entry : RowReasons.Bare c (Code.entry c) := .inl c.entry_caller
  have point := (SourceStops.settled_of_run entry (PlainPoints.rows_plain texts real) reach st mem).1 f frame
  show (f.point.callAct?).getD f.act = f.act
  rcases point with plain | ⟨_, _, launched, _⟩
  · simp only [SourcePt.callAct?, plain, Option.getD_none]
  · simp only [SourcePt.callAct?, launched, Option.getD_none]

end Kernel
