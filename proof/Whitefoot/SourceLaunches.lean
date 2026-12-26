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
are formed and its views have their members, each launch fits its view
(`siteCode_launchesFit`).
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

/-- A member's control moved launches a site, or transfers, only where the
source's does. -/
theorem MemberAt.control_straight (w : MemberAt) (own : ActId) {c : Control SourcePt} (h : c.Straight) :
    (w.control own c).Straight := by
  cases c <;> first | exact True.intro | exact h

/-- A row of a source's code is a site's launch, or one that neither launches a
site nor makes a self-tail transfer. -/
theorem SiteCode.rowAt_straight (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Straight (Code.rowAt c pt act) ∨
      ∃ s, c.siteAt pt = some s ∧
        (Code.rowAt c pt act : Row SourcePt) = siteRow c.base.params c.base.source s pt act := by
  have source : ∀ q, RowFinishes Control.Straight (sourceRowOf c.base.params c.base.source posInfo q act) :=
    fun _ => sourceRowWith_straight _ _ _ _ _ _
  have plain : ∀ q, RowFinishes Control.Straight (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  exact c.rowAt_cases pt act
    (K := fun r => RowFinishes Control.Straight r ∨
      ∃ s, c.siteAt pt = some s ∧ r = siteRow c.base.params c.base.source s pt act)
    (fun s site => .inr ⟨s, site, rfl⟩) (.inl (source pt)) (fun _ => .inl (plain pt))
    (.inl (.finish _ True.intro))
    (fun _ _ _ _ => .inl (memberCallRow_finishes (fun _ _ _ _ => True.intro) _ _ _ _))
    fun w _ _ => .inl (w.row_finishes act (fun _ => w.control_straight act) (plain _))

/-- The members a site launches from a point: the entries `siteMember` gives a
run's statements, or iterations of a counted loop, each with a value of its
binder. -/
def SourceSite.Launches (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId)
    (ms : List (SourcePt × List (String × Held))) : Prop :=
  ∃ f, src.fn? s.fn = some f ∧
    match s.form with
    | .run => s.positions.mapM (siteMember prm src s f pt.inside act) = .ok ms
    | _ => ∃ pi, posInfo f s.first = some pi ∧ ∀ e ∈ ms, ∃ v : Int,
        e.2 = (loopBinder pi.stmt s.first, Held.owned (.int 64 false v)) ::
          (loopMember s.fn pt.inside act s.first pi).inputs

/-- The row of a site stops for a reason of its own or launches the site's
members, with no cell. -/
theorem siteRow_launches (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    (∃ why, siteRow prm src s pt act = .outside why) ∨
      ∃ ms next, s.Launches prm src pt act ms ∧ siteRow prm src s pt act = .finish (.overlap ms [] next) := by
  have loop : ∀ f, src.fn? s.fn = some f → s.form ≠ .run →
      (∃ why, siteRow prm src s pt act = .outside why) ∨
        ∃ ms next, s.Launches prm src pt act ms ∧ siteRow prm src s pt act = .finish (.overlap ms [] next) := by
    intro f fn form
    cases info : posInfo f s.first with
    | none =>
      refine .inl ⟨whyNormalExit, ?_⟩
      cases kind : s.form with
      | run => exact absurd kind form
      | loop | certified => simp only [siteRow, fn, kind, info] <;>
        (first | rfl | (split <;> first | rfl | (exfalso; simp_all)))
    | some pi =>
      cases into : enterWith f.body s.first 0 with
      | none =>
        refine .inl ⟨whyNormalExit, ?_⟩
        cases kind : s.form with
        | run => exact absurd kind form
        | loop | certified => simp only [siteRow, fn, kind, info, into] <;>
        (first | rfl | (split <;> first | rfl | (exfalso; simp_all)))
      | some first =>
        by_cases launch : ∃ lower upper inside, pt.caller = some (.launch lower upper inside)
        · obtain ⟨lower, upper, inside, role⟩ := launch
          right
          refine ⟨(List.range (upper - lower).toNat).map fun (k : Nat) =>
            ((loopMember s.fn pt.inside act s.first pi).next { fn := s.fn, pos := first.1.1, phase := first.1.2 },
              (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) ::
                (loopMember s.fn pt.inside act s.first pi).inputs),
            backTo pt.inside { fn := s.fn, pos := s.first, phase := leavePhase 1 }, ⟨f, fn, ?_⟩, ?_⟩
          · cases kind : s.form with
            | run => exact absurd kind form
            | loop | certified =>
              refine ⟨pi, info, fun e he => ?_⟩
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
              exact ⟨_, rfl⟩
          · obtain ⟨⟨firstPos, firstPhase⟩, passed⟩ := first
            cases kind : s.form with
            | run => exact absurd kind form
            | loop | certified => simp only [siteRow, fn, kind, info, into, role]
        · left
          refine ⟨whyNormalExit, ?_⟩
          cases kind : s.form with
          | run => exact absurd kind form
          | loop | certified =>
            simp only [siteRow, fn, kind, info, into]
            split
            · rename_i role
              exact absurd ⟨_, _, _, role⟩ launch
            · rfl
  cases fn : src.fn? s.fn with
  | none => exact .inl ⟨"a site in no function of the source", by simp only [siteRow, fn]⟩
  | some f =>
    by_cases form : s.form = .run
    · cases entries : s.positions.mapM (siteMember prm src s f pt.inside act) with
      | error why => exact .inl ⟨why, by simp only [siteRow, fn, form, entries]⟩
      | ok ms =>
        cases last : s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
        | none => exact .inl ⟨whyNormalExit, by simp only [siteRow, fn, form, entries, last]⟩
        | some x =>
          refine .inr ⟨ms, _, ⟨f, fn, ?_⟩, by simp only [siteRow, fn, form, entries, last]; rfl⟩
          simp only [form]
          exact entries
    · exact loop f fn form

/-- A row of a source's code that launches a site is the site's, and gives the
launch whatever the store holds: a loop's header read its range one step
before. -/
theorem SiteCode.launch_row {c : SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId} {t t' : Store}
    {evs : List RowEvent} {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (h : execRow r (Code.rowAt c pt act) t [] = .ok t' evs (.overlap members cells next)) :
    ∃ s, c.siteAt pt = some s ∧ s.Launches c.base.params c.base.source pt act members ∧ cells = [] ∧
      (Code.rowAt c pt act : Row SourcePt) = .finish (.overlap members cells next) := by
  rcases c.rowAt_straight pt act with straight | ⟨s, site, row⟩
  · exact (own_execRow_finishes r straight h).elim
  · rcases siteRow_launches c.base.params c.base.source s pt act with ⟨why, stop⟩ | ⟨ms, next', made, launch⟩
    · rw [row, stop] at h
      cases h
    · rw [row, launch] at h
      cases h
      exact ⟨s, site, made, rfl, row.trans launch⟩

theorem siteCode_sitesAnyStore (c : SiteCode) : SitesAnyStore (P := SourcePt) c := by
  intro r pt act s s' evs members cells next h t
  obtain ⟨_, _, _, _, row⟩ := SiteCode.launch_row h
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
  rcases c.rowAt_straight pt act with straight | ⟨s, _, row⟩
  · exact noTail_of_finishes straight
  · rw [row]
    rcases siteRow_launches c.base.params c.base.source s pt act with ⟨why, stop⟩ | ⟨_, _, _, launch⟩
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
from, where the reader's sites are formed and its views have their members. -/
theorem siteCode_launchesFit {Q : Type} {c : SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} (formed : SitesFormed c) (read : ViewsHaveTheirMembers c J views)
    (den : Machine SourcePt → Frame SourcePt → Nat → Q → Place → Prop) :
    LaunchesFitTheirViews c env J views den := by
  intro _ m _ _ _ _ m₀ st f callers s' accs members cells next passed there mode pending frames row
  obtain ⟨start, rest⟩ := passed
  have site : AtSite c m₀ st f members cells next :=
    ⟨strand?_of_nodup (strandIds_nodup start) there, pending, mode, ⟨callers, frames⟩, s', accs, row⟩
  obtain ⟨s, here, ⟨_, _, entries⟩, none, _⟩ := SiteCode.launch_row row
  subst none
  rw [LaunchViews.viewsAt_atSite (siteCode_sitesAnyStore c) views start rest site]
  obtain ⟨view, plain⟩ := read f.point s here
  obtain ⟨_, _, sound⟩ := formed s (List.mem_of_find?_eq_some here)
  refine ⟨?_, fun i => ?_, fun i cl h => ?_⟩
  · unfold SourceSite.HasView at view
    cases form : s.form with
    | run =>
      simp only [form] at view entries sound
      obtain ⟨ms, view, length⟩ := view
      have two := sound.1
      have count : members.length = s.count := by
        rw [mapM_ok_length entries]
        simp [SourceSite.positions]
      have more : s.count ≠ 1 := by omega
      rw [view]
      simp [SiteView.fitsLaunch, length, count, more]
    | loop =>
      simp only [form] at view
      obtain ⟨_, view⟩ := view
      rw [view]
      rfl
    | certified =>
      simp only [form] at view
      obtain ⟨_, view⟩ := view
      rw [view]
      rfl
  · rw [plain i]
    simp
  · simp at h

end Kernel
