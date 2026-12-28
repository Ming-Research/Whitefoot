import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.Unlaunched

/-!
# No strand of an execution that launches no group stands at a member's point

An execution in which no row launches a parallel group (`LaunchesNone`) begins
no member, so each frame of it stands at a point of the source with no caller,
or at the point where a group would be launched (`RowReasons.Bare`). There a
frame's statement is read in the frame's own activation (`plainPoints`), and
the frame a strand runs next stands at a point with no caller
(`plainPoints_running`). Chapter 8's described programs take it as a premise
(`DescribePremises.unlaunched`), which #2253 removes.
-/

namespace Kernel

namespace PlainPoints

variable {ty : SourceTyping}

/-- Each row a strand of such an execution of an accepted program runs at such a point
goes on at such points. -/
theorem rows_plain {c : Started SiteCode} {env : Env} (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code) (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (never : LaunchesNone c env) :
    SourceStops.RowsRunSettled c env (RowReasons.Bare c.code) := by
  intro m s st f store events k run point row
  have good : c.code.Good f.point := by
    obtain ⟨reach, _, found, _, _, _, frames⟩ := run
    exact (SourceStops.settled (siteCode_rowsSettle accepts formed follow texts once) reach st
      (List.mem_of_find?_eq_some found)).1 f (by rw [frames]; exact List.mem_cons_self)
  have whole := row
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
    · exact (never m s st f run _ _ _ _ _ whole).elim
    · have outside : f.point.inside = none := by
        rcases point with plain | ⟨_, _, role, _⟩
        · simp only [SourcePt.inside, plain]
        · simp only [SourcePt.inside, role]
      rw [outside] at there ⊢
      show RowReasons.Bare c.code _
      exact Or.inr ⟨_, refs, rfl, there⟩

end PlainPoints

/-- Every frame of a machine of such an execution of an accepted program
stands at a point of the source with no caller, or at the point where a site
would be launched. -/
theorem barePoints {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) (never : LaunchesNone c env)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, RowReasons.Bare c.code f.point :=
  fun st mem => (SourceStops.settled_of_run (c := c) (G := RowReasons.Bare c.code) (.inl c.code.entry_caller)
    (PlainPoints.rows_plain accepts formed follow texts once never) reach st mem).1

/-- Such a point is no member's call, so the statement of each frame is read in
the frame's own activation. -/
theorem plainPoints {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) (never : LaunchesNone c env)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act := by
  intro st mem f frame
  have point := barePoints accepts formed follow texts once never reach st mem f frame
  show (f.point.callAct?).getD f.act = f.act
  rcases point with plain | ⟨_, _, launched, _⟩
  · simp only [SourcePt.callAct?, plain, Option.getD_none]
  · simp only [SourcePt.callAct?, launched, Option.getD_none]

/-- The frame a strand of such an execution runs a row of next stands at a point
of the source with no caller: at the point where a site would be launched the
next row is the launch. -/
theorem plainPoints_running {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) (never : LaunchesNone c env)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame c env m s st f) : f.point.caller = none := by
  have mine : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, _, frames⟩ := run
    rw [frames]
    exact List.mem_cons_self
  have point := barePoints accepts formed follow texts once never run.1 st (List.mem_of_find?_eq_some run.2.2.1) f mine
  rcases point with plain | ⟨_, _, role, launched⟩
  · exact plain
  · exfalso
    obtain ⟨at_, site⟩ := Option.isSome_iff_exists.mp launched
    obtain ⟨ms, cells, next, row⟩ := RowReasons.siteRow_launched formed site role f.act
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) = .finish (.overlap ms cells next) := by
      show c.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
      exact row
    exact never m s st f run m.store [] ms cells next (by rw [begins]; rfl)

end Kernel
