import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.Realizes

/-!
# No strand stands at a member's point before the first launch

While no row executed so far began an overlap site, each frame of a machine
stands at a point of the source with no caller, or at the point where a site
would be launched (`RowReasons.Bare`, `barePoints`). There a frame's statement is
read in the frame's own activation (`plainPoints`). Where no strand begins a
site next either, the frame a strand runs next stands at a point with no caller
(`plainPoints_running`).

`LaunchFreeAt` states the condition at one machine. A machine whose rows
realize their nodes meets it (`launchFreeAt_of_rows`), since a row that begins an
overlap site realizes no node (`controlMatches`), whether or not the site's
members then overlap. So `RealizesProgram` excludes every launch. #1890 lets a
body have a node for a site.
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

/-- No strand of `m` begins an overlap site with its next row. -/
def LaunchFreeAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (store : Store) (events : List RowEvent)
    (members : List (SourcePt × List (String × Held))) (cells : List Cell) (next : SourcePt),
    RunningFrame c env m s st f →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] ≠ .ok store events (.overlap members cells next)

/-- No executed row on a way to `m` began an overlap site. -/
def LaunchFree (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop :=
  ∀ u, StrictlyBefore c env m u → LaunchFreeAt c env u

/-- A machine whose rows realize their nodes begins no site. -/
theorem launchFreeAt_of_rows {c : Started SiteCode} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}
    {m : Machine SourcePt} (rows : RowsRealizeAt c env tc pr prog nodeOf val m) : LaunchFreeAt c env m := by
  intro s st f store events members cells next run row
  obtain ⟨fn, j, _, step, _⟩ := rows s st f run
  rw [row] at step
  exact overlap_unrealized step

/-- Nor does any machine of a realized program. -/
theorem launchFree_of_real {c : Started SiteCode} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}
    (real : RealizesProgram c env tc pr prog nodeOf val) (m : Machine SourcePt) : LaunchFreeAt c env m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
  exact launchFreeAt_of_rows (steps m trivial)

/-- Each row a strand runs at such a point goes on at such points, where it
begins no site. -/
theorem rows_plain {c : Started SiteCode} {env : Env} (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code) (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {m : Machine SourcePt}
    (none_ : LaunchFreeAt c env m) : SourceStops.RowsSettledAt c env (RowReasons.Bare c.code) m := by
  intro s st f store events k run point row
  have good : c.code.Good f.point := by
    obtain ⟨reach, _, found, _, _, _, frames⟩ := run
    exact (SourceStops.settled (siteCode_rowsSettle accepts formed follow texts once) reach st
      (List.mem_of_find?_eq_some found)).1 f (by rw [frames]; exact List.mem_cons_self)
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
    have ran := row
    rw [begins] at row
    rcases own_execRow_finishes _ (RowReasons.siteRow_controls site f.act) row with ⟨_, _, _, rfl⟩ | ⟨refs, rfl, there⟩
    · exact (none_ s st f _ _ _ _ _ run ran).elim
    · have outside : f.point.inside = none := by
        rcases point with plain | ⟨_, _, role, _⟩
        · simp only [SourcePt.inside, plain]
        · simp only [SourcePt.inside, role]
      rw [outside] at there ⊢
      show RowReasons.Bare c.code _
      exact Or.inr ⟨_, refs, rfl, there⟩

end PlainPoints

/-- Where no step so far began a site, every frame of a machine stands at a
point of the source with no caller, or at the point where a site would be
launched. -/
theorem barePoints {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (past : PlainPoints.LaunchFree c env m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, RowReasons.Bare c.code f.point :=
  fun st mem => (SourceStops.settled_of_past (c := c) (G := RowReasons.Bare c.code) (.inl c.code.entry_caller) reach
    (fun u before => PlainPoints.rows_plain accepts formed follow texts once (past u before)) st mem).1

/-- Such a point is no member's call, so the statement of each frame is read in
the frame's own activation. -/
theorem plainPoints {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (past : PlainPoints.LaunchFree c env m) :
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act := by
  intro st mem f frame
  have point := barePoints accepts formed follow texts once reach past st mem f frame
  show (f.point.callAct?).getD ((f.point.inside.map (·.base)).getD f.act) = f.act
  rcases point with plain | ⟨_, _, launched, _⟩
  · simp only [SourcePt.callAct?, SourcePt.inside, plain, Option.map_none, Option.getD_none]
  · simp only [SourcePt.callAct?, SourcePt.inside, launched, Option.map_none, Option.getD_none]

/-- Where the next row begins no site either, the frame that runs it stands at
a point of the source with no caller. -/
theorem plainPoints_running {ty : SourceTyping} {c : Started SiteCode} {env : Env}
    (accepts : sourceRejections c.code.base.params c.code.base.source ty = []) (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) {m : Machine SourcePt}
    (past : PlainPoints.LaunchFree c env m) (now : PlainPoints.LaunchFreeAt c env m)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} (run : RunningFrame c env m s st f) :
    f.point.caller = none := by
  have mine : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, _, frames⟩ := run
    rw [frames]
    exact List.mem_cons_self
  have point := barePoints accepts formed follow texts once run.1 past st (List.mem_of_find?_eq_some run.2.2.1) f mine
  rcases point with plain | ⟨_, _, role, launched⟩
  · exact plain
  · exfalso
    obtain ⟨at_, site⟩ := Option.isSome_iff_exists.mp launched
    obtain ⟨ms, cells, next, row⟩ := RowReasons.siteRow_launched formed site role f.act
    have begins : (Code.rowAt c f.point f.act : Row SourcePt) = .finish (.overlap ms cells next) := by
      show c.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
      exact row
    have ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok m.store [] (.overlap ms cells next) := by
      rw [begins]
      rfl
    exact now s st f _ _ _ _ _ run ran

end Kernel
