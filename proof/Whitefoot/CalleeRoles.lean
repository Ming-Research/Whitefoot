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

def Roles (f : Frame SourcePt) (ctl : Control SourcePt) : Prop :=
  ctl.Leads (fun q => q.memberOf = none) (fun q => SameRole q f.point) ∨
    ∃ entries cells next, ctl = .overlap entries cells next ∧ SameRole next f.point ∧
      ∀ e ∈ entries, Wraps f.readAct e.1 ∧ SavedAt f e.1

theorem site_roles {code : SiteCode} {s : SourceSite} (site : code.siteAt f.point = some s) :
    RowFinishes (Roles f) (siteRow code.base.params code.base.source s f.point f.act) := by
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
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · split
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
    obtain ⟨p, _, at_⟩ := SourceCopies.mapM_ok_mem ok e he
    rw [read]
    refine ⟨⟨_, p, (member_begins at_).1⟩, ?_⟩
    intro w inside
    obtain ⟨_, _, ⟨_, _, eq⟩ | eq⟩ := siteMember_entry at_
    · rw [eq] at inside
      cases inside
    · rw [eq, next_inside] at inside
      cases inside
      exact ⟨_, rfl⟩
  · split
    · refine .finish _ (.inr ⟨_, _, _, rfl, back _ rfl, ?_⟩)
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rw [read]
      refine ⟨⟨_, _, memberOf_next _ _⟩, ?_⟩
      intro w inside
      rw [next_inside] at inside
      cases inside
      exact ⟨_, rfl⟩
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
    ctl.Settled c.code.Good ∧ Roles f ctl := by
  have settle := siteCode_rowsSettle (c := c) i.accepts i.formed (sitesFollow_of_formed i.formed) i.texts i.once
  have settled := (settle.rows f.point f.act good).exec row
  refine ⟨settled, ?_⟩
  cases site : c.code.siteAt f.point with
  | none => exact .inl (nonSiteRoles (b := c) (f := f) i.accepts i.texts i.once good site row settled)
  | some s =>
    change execRow r (c.code.rowAt f.point f.act) before [] = _ at row
    simp only [SiteCode.rowAt, site] at row
    exact own_execRow_finishes r (site_roles site) row

theorem inputs {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (rows : RowPremises w src env start received)
    (accepts : sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [])
    (formed : SitesFormed (R.code src)) : Inputs (R.started src start received) (R.typing src) :=
  ⟨accepts, formed, rows.texts, rows.once⟩

#print axioms Inputs.rows

end Kernel.CalleeRows
