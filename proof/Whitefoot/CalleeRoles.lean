module

public import Whitefoot.CalleeHistory
public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.SourceCopies
public import Whitefoot.SafetyPremises.Rows

/-! # Where each frame gets its reading activation

A continuation keeps the member identity, even over a wait. A function
entry has none. An overlap creates members of the launching body in both
execution orders. -/

@[expose] public section


namespace Kernel.CalleeRows

open DescribeProof.MemberStacks RowReasons SourceJoins

variable {c : Started SiteCode} {f g : Frame SourcePt} {p : SourcePt}

theorem role_iff : p.memberRole = true ↔ p.memberOf ≠ none := by
  unfold SourcePt.memberRole SourcePt.memberOf
  cases p.callAct? <;> cases p.inside <;> simp

theorem same_read (act : g.act = f.act) (same : g.point.memberOf = f.point.memberOf) :
    g.readAct = f.readAct := by
  cases role : f.point.memberOf with
  | none => rw [readAct_of_none (same.trans role), readAct_of_none role, act]
  | some v =>
    obtain ⟨fn, q, base⟩ := v
    exact (readAct_of_some (same.trans role)).trans (readAct_of_some role).symm

def Wraps (a : ActId) (q : SourcePt) : Prop :=
  ∃ fn pos, q.memberOf = some (fn, pos, a)

/-- Every saved name was resolved at the frame launching this entry. -/
def SavedAt (f : Frame SourcePt) (q : SourcePt) : Prop :=
  ∀ w, q.inside = some w → ∃ names, w.seen = seenNames f.point.inside f.act names

/-- The table and the region of member `w` are those a site's launch gives it from
inside `inside`, run by the activation `act`, and its region lies in the
launching member's. -/
def LaunchedAt (code : SiteCode) (inside : Option MemberAt) (act : ActId) (w : MemberAt) : Prop :=
  (∃ s ∈ code.sites, ∃ g pi refs, code.base.source.fn? s.fn = some g ∧
    ((s.form = .run ∧ ∃ p ∈ s.positions, posInfo g p = some pi ∧ w = runMember s.fn g inside act p pi refs) ∨
      (s.form ≠ .run ∧ posInfo g s.first = some pi ∧ w = loopMember s.fn g inside act s.first pi refs))) ∧
  ∀ v, inside = some v → code.base.source.fn? v.fn = code.base.source.fn? w.fn ∧ v.region <+: w.region

/-- A point of a member of another is of a member. -/
theorem member_inside {w : MemberAt} (here : p.inside = some w) : p.memberOf ≠ none := by
  intro free
  cases here.symm.trans (outside_of_free free)

theorem called_same {q : SourcePt} (same : SameRole q p) {a : ActId} (called : q.callAct? = some a) :
    p.callAct? = some a := by
  have none_ : p.inside = none := by
    rw [← same.2]
    simp only [SourcePt.inside, called_role called]
  have role := same.1
  cases other : p.callAct? with
  | none =>
    rw [memberOf_uncalled other, none_] at role
    simp [SourcePt.memberOf, called] at role
  | some b =>
    simp only [SourcePt.memberOf, called, other, Option.some.injEq, Prod.mk.injEq] at role
    rw [role.2.2]

/-- A call launched outside any member is read in the launching activation. -/
theorem called_act {q : SourcePt} (role : Wraps f.readAct q) {a : ActId} (called : q.callAct? = some a)
    (plain : f.point.memberOf = none) : a = f.act := by
  obtain ⟨_, _, entry⟩ := role
  simp only [SourcePt.memberOf, called, Option.some.injEq, Prod.mk.injEq] at entry
  exact entry.2.2.trans (readAct_of_none plain)

/-- Only a launch outside any member makes a member that is a call. -/
theorem called_outside {prm : RowParams} {src : Source} {s : SourceSite} {g : SourceFn} {inside : Option MemberAt}
    {act : ActId} {refs : List (String × Held)} {at_ : SPos} {e : SourcePt × List (String × Held)}
    (made : siteMember prm src s g inside act refs at_ = .ok e) {a : ActId} (called : e.1.callAct? = some a) :
    inside = none := by
  unfold siteMember at made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · rename_i shape
    exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1
  · cases made
    cases called.symm.trans (MemberAt.next_called _ _)

def Roles (code : SiteCode) (f : Frame SourcePt) (ctl : Control SourcePt) : Prop :=
  ctl.Leads (fun q => q.memberOf = none) (fun q => SameRole q f.point) ∨
    ∃ entries cells next, ctl = .overlap entries cells next ∧ SameRole next f.point ∧
      ∀ e ∈ entries, Wraps f.readAct e.1 ∧ SavedAt f e.1 ∧
        (∀ w, e.1.inside = some w → LaunchedAt code f.point.inside f.act w) ∧
        ∀ a, e.1.callAct? = some a → f.point.memberOf = none

/-- A row goes on in the member it stands in. -/
theorem Roles.onward {code : SiteCode} {ctl : Control SourcePt} (roles : Roles code f ctl) :
    ∀ n ∈ ctl.continuations, n.inside = f.point.inside := by
  intro n mem
  rcases roles with regular | ⟨_, _, _, rfl, back, _⟩
  · cases ctl with
    | goto | join | joinOne | create | share | scopeExit | atomicEnd | host =>
      obtain rfl := List.mem_singleton.mp mem
      exact regular.2
    | call | start | atomicBegin =>
      obtain rfl := List.mem_singleton.mp mem
      exact regular.2.2
    | ret | tail | endExecution => cases mem
    | overlap | close | input => exact regular.elim
  · obtain rfl := List.mem_singleton.mp mem
    exact back.2

theorem site_roles {code : SiteCode} {s : SourceSite} (site : code.siteAt f.point = some s)
    (good : code.Good f.point) : RowFinishes (Roles code f) (siteRow code.base.params code.base.source s f.point f.act) := by
  have uncalled : f.point.callAct? = none := by
    cases called : f.point.callAct? with
    | none => rfl
    | some a =>
      obtain ⟨⟨fn, pos, phase, who⟩, act, dests, origin⟩ := f
      have role : who = some (.call a) := called_role called
      subst role
      rw [SiteCode.no_launch] at site
      cases site
  have read : f.readAct = reaching f.point.inside f.act := by
    show f.point.callAct?.getD _ = _
    rw [uncalled]
    rfl
  have back : ∀ q : SourcePt, q.caller = none → SameRole (backTo f.point.inside q) f.point := by
    intro q plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    refine ⟨?_, inside⟩
    rw [memberOf_uncalled called, memberOf_uncalled uncalled, inside]
  have listed : s ∈ code.sites := List.mem_of_find?_eq_some site
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  have within : ∀ v, f.point.inside = some v →
      code.base.source.fn? v.fn = code.base.source.fn? s.fn ∧ v.region <+: s.first := by
    intro v here
    obtain ⟨_, near, under⟩ := (launching site good).inside v here
    rw [at_.1.1, at_.1.2]
    exact ⟨near.symm, under⟩
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · rename_i form
    split
    rotate_left
    · refine readRefs_finishes _ (fun refs => .finish _ (.inl ?_)) _ _
      refine ⟨?_, rfl⟩
      change SourcePt.memberOf { f.point with caller := some (.launch none refs f.point.inside) } = _
      rw [memberOf_uncalled uncalled]
      exact memberOf_uncalled rfl
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ (.inr ⟨ms, _, _, rfl, back _ rfl, ?_⟩)
    intro e he
    obtain ⟨p, position, made⟩ := SourceCopies.mapM_ok_mem ok e he
    rw [read]
    obtain ⟨pi, info, entry⟩ := siteMember_entry made
    refine ⟨⟨_, p, (member_begins made).1⟩, ?_, ?_,
      fun _ called => by simp [memberOf_uncalled uncalled, called_outside made called]⟩
    all_goals
      intro w inside
      rcases entry with ⟨_, _, eq⟩ | eq
      · rw [eq] at inside
        cases inside
      rw [eq, next_inside] at inside
      cases inside
    · exact ⟨_, rfl⟩
    · exact ⟨⟨s, listed, body, pi, _, fn, .inl ⟨form, p, position, info, rfl⟩⟩,
        fun v here => ⟨(within v here).1, run_under site good form here position⟩⟩
  · rename_i form
    split
    · rename_i info _ _
      refine .finish _ (.inr ⟨_, _, _, rfl, back _ rfl, ?_⟩)
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rw [read]
      refine ⟨⟨_, _, memberOf_next _ _⟩, ?_, ?_,
        fun _ called => by cases called.symm.trans (MemberAt.next_called _ _)⟩
      all_goals
        intro w inside
        rw [next_inside] at inside
        cases inside
      · exact ⟨_, rfl⟩
      · exact ⟨⟨s, listed, body, _, _, fn, .inr ⟨form, info, rfl⟩⟩,
          fun v here => ⟨(within v here).1, (within v here).2.trans (List.prefix_append _ _)⟩⟩
    · exact .outside _

structure Inputs (c : Started SiteCode) (ty : SourceTyping) : Prop where
  accepts : sourceRejections c.code.base.params c.code.base.source ty = []
  formed : SitesFormed c.code
  texts : ReaderTexts c.code.base.params c.code.base.source
  once : ty.SettlesAsRows c.code.base.params c.code.base.source

variable {ty : SourceTyping}

theorem Inputs.rows (i : Inputs c ty) {r : StrandReach} {before store : Store}
    {events : List RowEvent} {ctl : Control SourcePt} (good : c.code.Good f.point)
    (row : execRow r (Code.rowAt c f.point f.act) before [] = .ok store events ctl) :
    ctl.Settled c.code.Good ∧ Roles c.code f ctl := by
  have settle := siteCode_rowsSettle (c := c) i.accepts i.formed (sitesFollow_of_formed i.formed) i.texts i.once
  have settled := (settle.rows f.point f.act good).exec row
  refine ⟨settled, ?_⟩
  cases site : c.code.siteAt f.point with
  | none => exact .inl (nonSiteRoles (b := c) (f := f) i.accepts i.texts i.once good site row settled)
  | some s =>
    change execRow r (c.code.rowAt f.point f.act) before [] = _ at row
    simp only [SiteCode.rowAt, site] at row
    exact own_execRow_finishes r (site_roles site good) row

theorem inputs {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (rows : RowPremises w src env start received)
    (accepts : sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [])
    (formed : SitesFormed (R.code src)) : Inputs (R.started src start received) (R.typing src) :=
  ⟨accepts, formed, rows.texts, rows.once⟩

#print axioms Inputs.rows

end Kernel.CalleeRows
