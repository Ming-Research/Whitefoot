import Whitefoot.LaunchViewsProof
import Whitefoot.SourceRowsProof
import Whitefoot.ContextParts

/-!
# The launches of a source's code

What the rows of a source's code with sites (`SiteCode`) give the statements
about its launches. Only the row of a site launches one, and it reads no
store (`siteCode_sitesAnyStore`), so a site has the view of its place at every
machine from the one a frame stands at it. No row makes a self-tail transfer,
so no member's first frame does (`siteCode_noTail`). Where a reader's sites
are of call statements and its views have their members, each launch fits its
view (`siteCode_launchesFit`).
-/

namespace Kernel

/-- A control that launches no site and makes no self-tail transfer. -/
def Control.Straight {P : Type} : Control P → Prop
  | .overlap _ _ _ => False
  | .tail _ _ _ => False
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
one that neither launches a site nor makes a self-tail transfer. -/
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

private theorem noTail_of_finishes {P : Type} {row : Row P} (h : RowFinishes Control.Straight row) : row.NoTail := by
  induction h with
  | read p k _ ih => exact ih
  | consume p k _ ih => exact ih
  | write p v next _ ih => exact ih
  | claim p u k _ ih => exact ih
  | outside why => exact True.intro
  | finish ctl straight =>
    show ctl.isTail = false
    cases ctl <;> first | rfl | exact straight.elim

/-- No row of a source's code ends with a self-tail transfer: the construct
table's `return musttail` row is not written yet (#1848). -/
theorem siteCode_noTail (c : SiteCode) (pt : SourcePt) (act : ActId) : (Code.rowAt c pt act : Row SourcePt).NoTail := by
  rcases c.rowAt_straight pt act with straight | ⟨s, _, _, _, row⟩
  · exact noTail_of_finishes straight
  · rw [row]
    rcases siteRow_launches c.base.params c.base.source s act with ⟨why, stop⟩ | ⟨_, _, _, _, _, launch⟩
    · rw [stop]
      exact True.intro
    · rw [launch]
      exact rfl

/-- A member's first frame makes no self-tail transfer, whatever the views. -/
theorem firstFramesMakeNoTail {Q : Type} (c : SiteCode) (env : Env) (views : SourcePt → SiteView Q) :
    FirstFramesMakeNoTail c env views :=
  fun _ _ _ _ _ _ => FirstFrameTailsIn.of_noTail fun pt act => siteCode_noTail c pt act

private theorem mapM_ok_length {A B E : Type} {f : A → Except E B} :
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
theorem siteCode_launchesFit {Q : Type} {c : SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} (formed : SitesFormed c) (read : ViewsHaveTheirMembers c J views)
    (den : Machine SourcePt → Frame SourcePt → Nat → Q → Place → Prop) :
    LaunchesFitTheirViews c env J views den := by
  intro _ m _ _ _ _ m₀ st f callers s' accs members cells next passed there mode pending frames row
  obtain ⟨start, rest⟩ := passed
  have site : AtSite c m₀ st f members cells next :=
    ⟨strand?_of_nodup (strandIds_nodup start) there, pending, mode, ⟨callers, frames⟩, s', accs, row⟩
  obtain ⟨s, _, here, caller, _, _, entries, none, _⟩ := SiteCode.launch_row row
  subst none
  rw [LaunchViews.viewsAt_atSite (siteCode_sitesAnyStore c) views start rest site]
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
