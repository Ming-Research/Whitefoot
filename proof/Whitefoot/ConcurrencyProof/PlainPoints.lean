import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.Realizes

/-!
# No strand of a realized program stands at a member's point

A row that begins an overlap site realizes no node (`controlMatches`), so an
execution of an accepted program whose rows realize its bodies
(`RealizesProgram`) begins no site, and each frame of it stands at a point of
the source with no caller, or at the point where a site would be launched
(`RowReasons.Bare`). There a frame's statement is read in the frame's own
activation (`plainPoints`), and the frame a strand runs next stands at a point
with no caller (`plainPoints_running`). It holds only while no body has a node for a site.
-/

namespace Kernel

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

/-- Any completed row at a site passed the check of the saved targets. -/
theorem targets_of_run {c : Started SiteCode} {pt : SourcePt} {act : ActId} {r : StrandReach}
    {t t' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : execRow r (Code.rowAt c pt act) t [] = .ok t' events ctl) :
    ∀ s, c.code.siteAt pt = some s → ¬ s.missingTarget c.code.base.params c.code.base.source pt = true := by
  intro s site missing
  change execRow r (c.code.rowAt pt act) t [] = _ at row
  simp only [SiteCode.rowAt, site, siteRow, missing, ↓reduceIte, execRow] at row
  cases row

/-- Each row a strand of an accepted and realized program runs at such a point
goes on at such points. -/
theorem rows_plain {c : Started SiteCode} {env : Env} (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code) (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val) :
    SourceStops.RowsRunSettled c env (RowReasons.Bare c.code) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
  intro m s st f store events k run point row
  obtain ⟨fn, j, _, step, _⟩ := steps m s st f run
  have good : c.code.Good f.point := by
    obtain ⟨reach, _, found, _, _, _, frames⟩ := run
    exact (SourceStops.settled (siteCode_rowsSettle accepts formed follow texts once) reach st
      (List.mem_of_find?_eq_some found)).1 f (by rw [frames]; exact List.mem_cons_self)
  rw [row] at step
  cases site : c.code.siteAt f.point with
  | none =>
    have plain : f.point.caller = none := by
      rcases point with plain | ⟨_, _, _, launched⟩
      · exact plain
      · rw [site] at launched
        cases launched
    have ends : RowEnds (Control.Settled (RowReasons.Bare c.code)) RowFine (Code.rowAt c f.point f.act) := by
      show RowEnds (Control.Settled (RowReasons.Bare c.code)) RowFine (c.code.rowAt f.point f.act)
      simp only [SiteCode.rowAt, site, plain]
      exact RowReasons.plainRow_ends texts plain (fun _ _ _ fn info rows =>
        SourceJoins.rows_stand accepts texts once (SourceJoins.good_steady good plain) fn info rows) f.act
    exact ends.exec row
  | some at_ =>
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) =
        siteRow c.code.base.params c.code.base.source at_ f.point f.act := by
      show c.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
    rw [begins] at row
    rcases own_execRow_finishes _ (RowReasons.siteRow_controls site f.act) row with ⟨_, _, _, rfl⟩ | ⟨refs, rfl, there⟩
    · exact (overlap_unrealized step).elim
    · have outside : f.point.inside = none := by
        rcases point with plain | ⟨_, _, role, _⟩
        · simp only [SourcePt.inside, plain]
        · simp only [SourcePt.inside, role]
      rw [outside] at there ⊢
      show RowReasons.Bare c.code _
      exact Or.inr ⟨_, refs, rfl, there⟩

end PlainPoints

/-- Every frame of a machine of an execution of an accepted and realized program
stands at a point of the source with no caller, or at the point where a site
would be launched. -/
theorem barePoints {Ty : Type} [DecidableEq Ty] {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, RowReasons.Bare c.code f.point :=
  fun st mem => (SourceStops.settled_of_run (c := c) (G := RowReasons.Bare c.code) (.inl c.code.entry_caller)
    (PlainPoints.rows_plain accepts formed follow texts once real) reach st mem).1

/-- Such a point is no member's call, so the statement of each frame is read in
the frame's own activation. -/
theorem plainPoints {Ty : Type} [DecidableEq Ty] {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act := by
  intro st mem f frame
  have point := barePoints accepts formed follow texts once real reach st mem f frame
  show (f.point.callAct?).getD f.act = f.act
  rcases point with plain | ⟨_, _, launched, _⟩
  · simp only [SourcePt.callAct?, plain, Option.getD_none]
  · simp only [SourcePt.callAct?, launched, Option.getD_none]

/-- The frame a strand of such an execution runs a row of next stands at a point
of the source with no caller: at the point where a site would be launched the
next row is the launch, which realizes no node. -/
theorem plainPoints_running {Ty : Type} [DecidableEq Ty] {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} (real : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame c env m s st f)
    (present : ∀ z, c.code.siteAt f.point = some z →
      ¬ z.missingTarget c.code.base.params c.code.base.source f.point = true) : f.point.caller = none := by
  have mine : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, _, frames⟩ := run
    rw [frames]
    exact List.mem_cons_self
  have point := barePoints accepts formed follow texts once real run.1 st (List.mem_of_find?_eq_some run.2.2.1) f mine
  rcases point with plain | ⟨_, _, role, launched⟩
  · exact plain
  · exfalso
    obtain ⟨at_, site⟩ := Option.isSome_iff_exists.mp launched
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
    obtain ⟨fn, j, _, step, _⟩ := steps m s st f run
    obtain ⟨ms, cells, next, row⟩ := RowReasons.siteRow_launched formed site role f.act (present at_ site)
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) = .finish (.overlap ms cells next) := by
      show c.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
      exact row
    rw [begins] at step
    simp only [execRow] at step
    exact PlainPoints.overlap_unrealized step

end Kernel
