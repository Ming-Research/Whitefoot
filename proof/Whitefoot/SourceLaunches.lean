import Whitefoot.LaunchViewsProof
import Whitefoot.SourceRowsProof
import Whitefoot.ContextParts
import Whitefoot.ConcurrencyProof.FirstFrames

/-!
# The launches of a source's code

What the rows of a source's code with sites (`SiteCode`) give the statements
about its launches. Only the row of a site launches one, and it reads no
store (`siteCode_sitesAnyStore`), so a site has the view of its place at every
machine from the one a frame stands at it. A member's first frame stands at
the member's entry, whose row makes its call, or at the point the call comes
back to, whose row returns (`SiteCode.MemberPoint`), so it makes no self-tail
transfer (`firstFramesMakeNoTail`): the transfers of the program are made in
the activations its calls begin [FN-10]. Where a reader's sites are of call
statements and its views have their members, each launch fits its view
(`siteCode_launchesFit`).
-/

namespace Kernel

/-- A control that launches no site. -/
def Control.Straight {P : Type} : Control P → Prop
  | .overlap _ _ _ => False
  | _ => True

theorem sourceRowWith_straight {P : Type} (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Straight (sourceRowWith mk prm src info pt act) := by
  apply (sourceRowWith_fromSource mk prm src info pt act).mono
  intro ctl h
  cases ctl <;> first | exact True.intro | exact h

private theorem memberCallRow_straight (prm : RowParams) (src : Source) (pt : SourcePt) (caller : ActId) :
    RowFinishes Control.Straight (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | (unfold callRow; apply RowFinishes.of_withArgs; intro)
    | split

/-- A site begins at the first point of its first statement. -/
theorem SiteCode.siteAt_phase {c : SiteCode} {pt : SourcePt} {s : SourceSite} (site : c.siteAt pt = some s)
    (caller : pt.caller = none) : pt.phase = 0 := by
  have at_ := List.find?_some site
  simp only [caller, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at at_
  exact at_.2.2

/-- A row of a source's code is a site's launch, at the site's first point, or
one that launches none. -/
theorem SiteCode.rowAt_straight (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Straight (Code.rowAt c pt act) ∨
      ∃ s, c.siteAt pt = some s ∧ pt.caller = none ∧ pt.phase = 0 ∧
        (Code.rowAt c pt act : Row SourcePt) = siteRow c.base.params c.base.source s act := by
  show RowFinishes Control.Straight (c.rowAt pt act) ∨
    ∃ s, c.siteAt pt = some s ∧ pt.caller = none ∧ pt.phase = 0 ∧
      c.rowAt pt act = siteRow c.base.params c.base.source s act
  cases site : c.siteAt pt with
  | none =>
    left
    simp only [SiteCode.rowAt, site]
    exact sourceRowWith_straight _ _ _ _ _ _
  | some s =>
    cases caller : pt.caller with
    | some a =>
      left
      simp only [SiteCode.rowAt, site, caller]
      split
      · exact .finish _ True.intro
      · exact memberCallRow_straight _ _ _ _
    | none =>
      right
      refine ⟨s, rfl, rfl, SiteCode.siteAt_phase site caller, ?_⟩
      simp only [SiteCode.rowAt, site, caller]

/-- The row of a site stops for a reason of its own or launches the entries
`siteMember` gives its statements, with no cell. -/
theorem siteRow_launches (prm : RowParams) (src : Source) (s : SourceSite) (act : ActId) :
    (∃ why, siteRow prm src s act = .outside why) ∨
      ∃ f ms next, src.fn? s.fn = some f ∧ s.positions.mapM (siteMember prm src s f act) = .ok ms ∧
        siteRow prm src s act = .finish (.overlap ms [] next) := by
  cases fn : src.fn? s.fn with
  | none => exact .inl ⟨"a site in no function of the source", by simp only [siteRow, fn]⟩
  | some f =>
    cases entries : s.positions.mapM (siteMember prm src s f act) with
    | error why => exact .inl ⟨why, by simp only [siteRow, fn, entries]⟩
    | ok ms =>
      cases last : s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
      | none => exact .inl ⟨whyNormalExit, by simp only [siteRow, fn, entries, last]⟩
      | some x => exact .inr ⟨f, ms, _, rfl, entries, by simp only [siteRow, fn, entries, last]; rfl⟩

/-- A row of a source's code that launches a site is the site's, and gives the
launch whatever the store holds. -/
theorem SiteCode.launch_row {c : SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId} {t t' : Store}
    {evs : List RowEvent} {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (h : execRow r (Code.rowAt c pt act) t [] = .ok t' evs (.overlap members cells next)) :
    ∃ s f, c.siteAt pt = some s ∧ pt.caller = none ∧ pt.phase = 0 ∧
      c.base.source.fn? s.fn = some f ∧
      s.positions.mapM (siteMember c.base.params c.base.source s f act) = .ok members ∧ cells = [] ∧
      (Code.rowAt c pt act : Row SourcePt) = .finish (.overlap members cells next) := by
  rcases c.rowAt_straight pt act with straight | ⟨s, site, caller, phase, row⟩
  · exact (own_execRow_finishes r straight h).elim
  · rcases siteRow_launches c.base.params c.base.source s act with
      ⟨why, stop⟩ | ⟨f, ms, next', fn, entries, launch⟩
    · rw [row, stop] at h
      cases h
    · rw [row, launch] at h
      cases h
      exact ⟨s, f, site, caller, phase, fn, entries, rfl, row.trans launch⟩

theorem siteCode_sitesAnyStore (c : SiteCode) : SitesAnyStore (P := SourcePt) c := by
  intro r pt act s s' evs members cells next h t
  obtain ⟨_, _, _, _, _, _, _, _, row⟩ := SiteCode.launch_row h
  rw [row]
  exact ⟨t, [], rfl⟩

/-! ## A member's first frame -/

/-- A point of a member's own: its entry, or the point its call comes back
to. Both carry the activation that reached the site. -/
def SiteCode.MemberPoint (c : SiteCode) (pt : SourcePt) : Prop :=
  (∃ s, c.siteAt pt = some s) ∧ pt.caller ≠ none

private theorem mapM_ok_from {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact fun _ mem => by cases mem
  | x :: l, ys, h => by
    simp only [List.mapM_cons] at h
    cases first : f x with
    | error e =>
      rw [first] at h
      cases h
    | ok y =>
      cases more : l.mapM f with
      | error e =>
        rw [first, more] at h
        cases h
      | ok zs =>
        rw [first, more] at h
        cases h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x, List.mem_cons_self, first⟩
        · obtain ⟨w, hw, eq⟩ := mapM_ok_from more z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩

private theorem siteMember_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {caller : ActId}
    {p : SPos} {e : SourcePt × List (String × Held)} (h : siteMember prm src s f caller p = .ok e) :
    e.1 = s.entry caller p := by
  unfold siteMember at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- Every member begins at a point of its own, and the row there makes the
member's call, which comes back to one, or returns. -/
theorem siteCode_rowsKeepFirst (c : SiteCode) : RowsKeepFirst c c.MemberPoint := by
  constructor
  · intro pt act
    rcases c.rowAt_straight pt act with straight | ⟨s, site, _, _, row⟩
    · exact straight.mono fun ctl no => by cases ctl <;> first | exact True.intro | exact no.elim
    · rw [row]
      rcases siteRow_launches c.base.params c.base.source s act with
        ⟨why, stop⟩ | ⟨f, ms, next, _, entries, launch⟩
      · rw [stop]
        exact .outside _
      · rw [launch]
        refine .finish _ fun e he => ?_
        obtain ⟨p, hp, made⟩ := mapM_ok_from entries e he
        rw [siteMember_entry made]
        have found : (c.siteAt (s.entry act p)).isSome = true := by
          unfold SiteCode.siteAt
          rw [List.find?_isSome]
          exact ⟨s, List.mem_of_find?_eq_some site, by simp [SourceSite.entry, hp]⟩
        obtain ⟨t, there⟩ := Option.isSome_iff_exists.mp found
        exact ⟨⟨t, there⟩, by simp [SourceSite.entry]⟩
  · rintro pt act ⟨⟨s, site⟩, own⟩
    show RowFinishes _ (c.rowAt pt act)
    have at_ := List.find?_some site
    cases called : pt.caller with
    | none => exact absurd called own
    | some caller =>
      simp only [SiteCode.rowAt, site, called]
      simp only [called, Option.isSome_some, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at at_
      have back : ∀ g, c.MemberPoint (memberReturn c.base.params g pt.fn pt.pos caller) := by
        intro g
        have found : (c.siteAt (memberReturn c.base.params g pt.fn pt.pos caller)).isSome = true := by
          unfold SiteCode.siteAt
          rw [List.find?_isSome]
          refine ⟨s, List.mem_of_find?_eq_some site, ?_⟩
          rw [memberReturn_returns]
          simp [memberReturn, at_.1, at_.2.2]
        exact ⟨Option.isSome_iff_exists.mp found, by simp [memberReturn]⟩
      split
      · exact .finish _ True.intro
      · unfold memberCallRow
        split
        · exact .outside _
        · split
          · split
            · exact .outside _
            · split
              · unfold callRow
                apply RowFinishes.of_withArgs
                intro args
                split
                · rename_i resumed
                  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
                  exact .finish _ (back _)
                · exact .outside _
              · exact .outside _
          · exact .outside _

/-- A member's first frame makes no self-tail transfer, whatever the views. -/
theorem firstFramesMakeNoTail {Q : Type} (c : Started SiteCode) (env : Env) (views : SourcePt → SiteView Q) :
    FirstFramesMakeNoTail c env views := by
  intro _ _ _ _ _ _ m₀ st f callers s' accs ctl y k passed there _ _ frames row tail member act
  have rows : RowsKeepFirst c c.code.MemberPoint :=
    ⟨(siteCode_rowsKeepFirst c.code).begins, (siteCode_rowsKeepFirst c.code).stays⟩
  have own : c.code.MemberPoint f.point :=
    (firstFrames rows passed.1 st there).frames f (by rw [frames]; exact List.mem_cons_self)
      ⟨by rw [act], k, by rw [act]; exact member⟩
  have stays := own_execRow_finishes st.reach (rows.stays f.point f.act own) row
  cases ctl <;> first | exact (stays : False).elim | (cases tail; done)

/-- An evaluation of a list's entries that ends gives one value for each. -/
theorem mapM_ok_length {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = .ok ys → ys.length = l.length
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | x :: l, ys, h => by
    simp only [List.mapM_cons] at h
    cases first : f x with
    | error e =>
      rw [first] at h
      cases h
    | ok y =>
      cases more : l.mapM f with
      | error e =>
        rw [first, more] at h
        cases h
      | ok zs =>
        rw [first, more] at h
        cases h
        rw [List.length_cons, List.length_cons, mapM_ok_length more]

/-- Each launch of a source's code fits the view of the place it is made
from, where the reader's sites are of call statements and its views have their
members. -/
theorem siteCode_launchesFit {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} (formed : SitesFormed c.code) (read : ViewsHaveTheirMembers c.code J views)
    (den : Machine SourcePt → Frame SourcePt → Nat → Q → Place → Prop) :
    LaunchesFitTheirViews c env J views den := by
  intro _ m _ _ _ _ m₀ st f callers s' accs members cells next passed there mode pending frames row
  obtain ⟨start, rest⟩ := passed
  have site : AtSite c m₀ st f members cells next :=
    ⟨strand?_of_nodup (strandIds_nodup start) there, pending, mode, ⟨callers, frames⟩, s', accs, row⟩
  obtain ⟨s, _, here, caller, _, _, entries, none, _⟩ := SiteCode.launch_row (c := c.code) row
  subst none
  rw [LaunchViews.viewsAt_atSite (c := c) (siteCode_sitesAnyStore c.code) views start rest site]
  obtain ⟨⟨ms, view, length⟩, plain⟩ := read f.point s here caller
  have two := (formed s (List.mem_of_find?_eq_some here)).1
  have count : members.length = s.count := by
    rw [mapM_ok_length entries]
    simp [SourceSite.positions]
  refine ⟨?_, fun i => ?_, fun i cl h => ?_⟩
  · have more : s.count ≠ 1 := by omega
    rw [view]
    simp [SiteView.fitsLaunch, length, count, more]
  · rw [plain i]
    simp
  · simp at h

end Kernel
