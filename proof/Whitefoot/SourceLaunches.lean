module

public import Whitefoot.LaunchViewsProof
public import Whitefoot.SourceRowsProof
public import Whitefoot.ContextParts
public import Whitefoot.ConcurrencyProof.FirstFrames

/-!
# The launches of a source's code

What the rows of a source's code with sites (`SiteCode`) give the statements
about its launches. Only the row of a site launches one, and it reads no
store: the step before it reads what the members are given, and the launching
point holds it (`siteCode_sitesAnyStore`). So a site has the view of its place at every
machine from the one a frame stands at it. A member's first frame stands at a
point of a member (`SourcePt.OfMember`), whose row makes no self-tail transfer
(`firstFramesMakeNoTail`): the transfers of the program are made in the
activations its calls begin [FN-10]. Where a reader's sites are formed and its
views have their members, each launch fits its view
(`siteCode_launchesFit`).
-/

@[expose] public section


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

/-- A member's control moved launches a site, or transfers, only where the
source's does. -/
theorem MemberAt.control_straight (w : MemberAt) (own : ActId) {c : Control SourcePt} (h : c.Straight) :
    (w.control own c).Straight := by
  cases c <;> first | exact True.intro | exact h

/-- A row of a source's code is a site's launch, at the site's first point, or
one that launches none. -/
theorem SiteCode.rowAt_straight (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Straight (Code.rowAt c pt act) ∨
      ∃ s, c.siteAt pt = some s ∧
        (Code.rowAt c pt act : Row SourcePt) = siteRow c.base.params c.base.source s pt act := by
  have source : ∀ q, RowFinishes Control.Straight (sourceRowOf c.base.params c.base.source posInfo q act) :=
    fun _ => sourceRowWith_straight _ _ _ _ _ _
  have plain : ∀ q, RowFinishes Control.Straight (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  have marked : ∀ q, RowFinishes Control.Straight (c.marking.plainRow q act) := fun q =>
    c.marking.plainRow_finishes q act (sourceRowWith_straight _ _ _ _ _ _) (fun _ => True.intro)
      fun _ _ _ _ => True.intro
  exact c.rowAt_cases pt act
    (K := fun r => RowFinishes Control.Straight r ∨
      ∃ s, c.siteAt pt = some s ∧ r = siteRow c.base.params c.base.source s pt act)
    (fun s site => .inr ⟨s, site, rfl⟩) (.inl (source pt)) (fun _ => .inl (plain pt))
    (.inl (.finish _ True.intro)) (fun w => .inl (w.handBack_finishes act True.intro))
    (fun _ _ _ _ => .inl (memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro))
    fun w _ _ => .inl (w.row_finishes act (fun _ => w.control_straight act) (marked _))

/-- The members a site launches from a point: the entries `siteMember` gives a
run's statements, or iterations of a counted loop, each with a value of its
binder and the references the point holds. -/
def SourceSite.Launches (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId)
    (ms : List (SourcePt × List (String × Held))) : Prop :=
  ∃ f, src.fn? s.fn = some f ∧
    match s.form with
    | .run => s.positions.mapM (siteMember prm src s f pt.inside act pt.refs) = .ok ms
    | _ => ∃ pi, posInfo f s.first = some pi ∧ ∀ e ∈ ms, ∃ v : Int,
        e.2 = (loopBinder pi.stmt s.first, Held.owned (.int 64 false v)) ::
          ((loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))).inputs ++ pt.refs)

/-- The row of a site stops for a reason of its own, goes on to the point that
holds what the members are given, or launches the site's members, with the
cells they accumulate. -/
theorem siteRow_launches (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    (∃ why, siteRow prm src s pt act = .outside why) ∨ RowFinishes Control.Straight (siteRow prm src s pt act) ∨
      ∃ ms next, s.Launches prm src pt act ms ∧ siteRow prm src s pt act = .finish (.overlap ms (s.launchCells prm src pt act) next) := by
  have loop : ∀ f, src.fn? s.fn = some f → s.form ≠ .run →
      (∃ why, siteRow prm src s pt act = .outside why) ∨
        ∃ ms next, s.Launches prm src pt act ms ∧ siteRow prm src s pt act = .finish (.overlap ms (s.launchCells prm src pt act) next) := by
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
        by_cases launch : ∃ lower upper refs inside, pt.caller = some (.launch (some (lower, upper)) refs inside)
        · obtain ⟨lower, upper, refs, inside, role⟩ := launch
          right
          refine ⟨(List.range (upper - lower).toNat).map fun (k : Nat) =>
            ((loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))).next { fn := s.fn, pos := first.1.1, phase := first.1.2 },
              (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) ::
                ((loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))).inputs ++ pt.refs)),
            backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }, ⟨f, fn, ?_⟩, ?_⟩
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
              exact absurd ⟨_, _, _, _, role⟩ launch
            · rfl
  cases fn : src.fn? s.fn with
  | none => exact .inl ⟨"a site in no function of the source", by simp only [siteRow, fn]⟩
  | some f =>
    by_cases form : s.form = .run
    · cases ready : s.ready f pt with
      | false =>
        refine .inr (.inl ?_)
        simp only [siteRow, fn, form, ready, Bool.false_eq_true, ↓reduceIte]
        exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
      | true =>
        cases entries : s.positions.mapM (siteMember prm src s f pt.inside act pt.refs) with
        | error why => exact .inl ⟨why, by simp only [siteRow, fn, form, ready, ↓reduceIte, entries]⟩
        | ok ms =>
          cases last : s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
          | none => exact .inl ⟨whyNormalExit, by simp only [siteRow, fn, form, ready, ↓reduceIte, entries, last]⟩
          | some x =>
            refine .inr (.inr ⟨ms, _, ⟨f, fn, ?_⟩,
              by simp only [siteRow, fn, form, ready, ↓reduceIte, entries, last]; rfl⟩)
            simp only [form]
            exact entries
    · exact (loop f fn form).imp_right .inr

/-- A row of a source's code that launches a site is the site's, and gives the
launch whatever the store holds: what it gives its members was read one step
before. -/
theorem SiteCode.launch_row {c : SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId} {t t' : Store}
    {evs : List RowEvent} {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (h : execRow r (Code.rowAt c pt act) t [] = .ok t' evs (.overlap members cells next)) :
    ∃ s, c.siteAt pt = some s ∧ s.Launches c.base.params c.base.source pt act members ∧
      cells = s.launchCells c.base.params c.base.source pt act ∧
      (Code.rowAt c pt act : Row SourcePt) = .finish (.overlap members cells next) := by
  rcases c.rowAt_straight pt act with straight | ⟨s, site, row⟩
  · exact (own_execRow_finishes r straight h).elim
  · rcases siteRow_launches c.base.params c.base.source s pt act with ⟨why, stop⟩ | straight | ⟨ms, next', made, launch⟩
    · rw [row, stop] at h
      cases h
    · rw [row] at h
      exact (own_execRow_finishes r straight h).elim
    · rw [row, launch] at h
      cases h
      exact ⟨s, site, made, rfl, row.trans launch⟩

section
variable {c : SiteCode} {m : Machine SourcePt} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}

/-- Source launch rows list bindings before the machine chooses whether
to overlap the members. -/
theorem SiteCode.binding_cell (site : AtSite c m st g members cells next)
    {cl : Cell} (mem : cl ∈ cells) :
    (∃ act name, cl.cell.root = .binding act name) ∧ cl.elements = none := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨_, _, _, listed, _⟩ := SiteCode.launch_row row
  rw [listed] at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨⟨_, _, rfl⟩, rfl⟩

theorem SiteCode.cell_mutable (site : AtSite c m st g members cells next)
    {cl : Cell} (mem : cl ∈ cells) : cl.cell.root.immutableB = false := by
  obtain ⟨_, _, root⟩ := (SiteCode.binding_cell site mem).1
  rw [root]
  rfl

/-- The original place of a part listed at a source launch. A callee
may name this same place through a reference parameter. -/
def SiteCode.AccumulationTarget (code : SiteCode) (p : Place) : Prop :=
  ∃ m st g members cells next, AtSite code m st g members cells next ∧
    ∃ x : CellPart, x.In cells ∧ x.cell = p

theorem SiteCode.AccumulationTarget.mutable_root {p : Place} (target : c.AccumulationTarget p) :
    p.root.immutableB = false := by
  obtain ⟨_, _, _, _, _, _, site, x, h, rfl⟩ := target
  obtain ⟨cl, mem, _, part⟩ := h.mem
  rw [part.root]
  exact SiteCode.cell_mutable site mem

end

theorem siteCode_sitesAnyStore (c : SiteCode) : SitesAnyStore (P := SourcePt) c := by
  intro r pt act s s' evs members cells next h t
  obtain ⟨_, _, _, _, row⟩ := SiteCode.launch_row h
  rw [row]
  exact ⟨t, [], rfl⟩

/-! ## A member's first frame -/

/-- A point of a member's own: the entry of one that is a call, or the point
the call comes back to, a point of any other member, or the launch of a site
that stands in one. -/
def SourcePt.OfMember (pt : SourcePt) : Prop :=
  match pt.caller with
  | some (.call _) | some (.member _) | some (.launch _ _ (some _)) => True
  | _ => False

theorem MemberAt.next_ofMember (w : MemberAt) (q : SourcePt) : (w.next q).OfMember := by
  unfold MemberAt.next
  split
  · split <;> exact True.intro
  · exact True.intro

private theorem backTo_ofMember : ∀ {inside : Option MemberAt}, inside ≠ none → ∀ q, (backTo inside q).OfMember
  | none, here, _ => absurd rfl here
  | some w, _, q => w.next_ofMember q

/-- A member's own row leaves its frame at a point of the member, or ends the
member: a self-tail transfer has no row there (`MemberAt.row`). -/
theorem MemberAt.row_staysFirst (w : MemberAt) (own : ActId) (row : Row SourcePt) :
    RowFinishes (Control.StaysFirst SourcePt.OfMember) (w.row own row) := by
  induction row with
  | read p k ih => exact .read _ _ ih
  | consume p k mark ih => exact .consume _ _ ih
  | write p v n ih => exact .write _ _ _ ih
  | claim p u k ih => exact .claim _ _ _ ih
  | outside why => exact .outside why
  | finish ctl =>
    cases ctl
    case tail => exact .outside _
    case ret => exact .finish _ True.intro
    case endExecution => exact .finish _ True.intro
    all_goals exact .finish _ (w.next_ofMember _)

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

private theorem siteMember_ofMember {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {e : SourcePt × List (String × Held)} (h : siteMember prm src s f inside act refs p = .ok e) : e.1.OfMember := by
  unfold siteMember at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact True.intro)
    | (cases h; exact MemberAt.next_ofMember _ _)

/-- A site begins its members at points of members, and a frame of a member
that launches one goes on at such a point. -/
private theorem siteRow_first (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun ctl => ctl.BeginsAt SourcePt.OfMember ∧
      (pt.inside ≠ none → ctl.StaysFirst SourcePt.OfMember)) (siteRow prm src s pt act) := by
  unfold siteRow
  split
  · exact .outside _
  · split
    · split
      · split
        · exact .outside _
        · rename_i ms launch
          split
          · exact .outside _
          · refine .finish _ ⟨fun e he => ?_, fun here => backTo_ofMember here _⟩
            obtain ⟨_, _, made⟩ := mapM_ok_from launch e he
            exact siteMember_ofMember made
      · refine readRefs_finishes _ (fun refs => .finish _ ⟨True.intro, fun here => ?_⟩) _ _
        show SourcePt.OfMember { pt with caller := some (.launch none refs pt.inside) }
        unfold SourcePt.OfMember
        cases inside : pt.inside with
        | none => exact absurd inside here
        | some _ => exact True.intro
    · split
      · refine .finish _ ⟨fun e he => ?_, fun here => backTo_ofMember here _⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact MemberAt.next_ofMember _ _
      · exact .outside _

/-- Every member begins at a point of a member, and the row there leaves its
frame at one, or ends the member. -/
theorem siteCode_rowsKeepFirst (c : SiteCode) : RowsKeepFirst c SourcePt.OfMember := by
  constructor
  · intro pt act
    rcases c.rowAt_straight pt act with straight | ⟨s, site, row⟩
    · exact straight.mono fun ctl no => by cases ctl <;> first | exact True.intro | exact no.elim
    · rw [row]
      exact (siteRow_first _ _ _ _ _).mono fun _ h => h.1
  · intro pt act own
    unfold SourcePt.OfMember at own
    cases role : pt.caller with
    | none =>
      rw [role] at own
      exact own.elim
    | some r =>
      refine c.rowAt_cases pt act (fun s site => ?_) ?_ (fun none => ?_) (.finish _ True.intro)
        (fun w => w.handBack_finishes act True.intro)
        (fun a _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ q back => ?_) fun w _ _ => w.row_staysFirst act _
      · refine (siteRow_first _ _ _ _ _).mono fun _ h => h.2 ?_
        cases r with
        | call a =>
          have at_ := List.find?_some site
          cases form : s.form <;> simp [role, form] at at_
        | member w => simp [SourcePt.inside, role]
        | launch range refs inside =>
          cases inside with
          | none =>
            rw [role] at own
            exact own.elim
          | some w => simp [SourcePt.inside, role]
      · unfold sourceRowOf sourceRowWith
        rw [role]
        exact .outside _
      · rw [role] at none
        cases none
      · show q.OfMember
        unfold SourcePt.OfMember
        rw [back]
        exact True.intro

/-- A member's first frame makes no self-tail transfer, whatever the views. -/
theorem firstFramesMakeNoTail {Q : Type} (c : Started SiteCode) (env : Env) (views : SourcePt → SiteView Q) :
    FirstFramesMakeNoTail c env views := by
  intro _ _ _ _ _ _ m₀ st f callers s' accs ctl y k passed there _ _ frames row tail member act
  have rows : RowsKeepFirst c SourcePt.OfMember :=
    ⟨(siteCode_rowsKeepFirst c.code).begins, (siteCode_rowsKeepFirst c.code).stays⟩
  have own : f.point.OfMember :=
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

/-- A row's family is an operation's and a mark's a mark's. -/
theorem CellBy.family_kind {h : CellBy} {fam : Family} (e : h.family? = some fam) :
    match h, fam with
    | .op _ _, .op _ _ => True
    | .mark _, .mark _ => True
    | _, _ => False := by
  cases h with
  | mark v =>
    cases e
    exact True.intro
  | op o t =>
    unfold CellBy.family? Family.ofRow at e
    dsimp only at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; exact True.intro)

/-- The family a launch reduces a cell by is the one its members accumulate it
by. -/
theorem SourceSite.cells_family {prm : RowParams} {src : Source} {s : SourceSite} {x : SiteCell}
    (h : x ∈ s.cells prm src) : x.how.family? = some x.family := by
  unfold SourceSite.cells at h
  split at h
  · unfold cellsOf at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
    obtain ⟨how, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, family, rfl⟩ := Option.map_eq_some_iff.mp h
    exact family
  · cases h

/-- Each launch of a source's code on the way to `m` fits the view of the place
it is made from, where the reader's sites are formed, its views have their
members and their accesses of a cell are of the place the launch lists. It reads
cells and position words at `m` alone. -/
theorem siteCode_launchesFitAt {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} (formed : SitesFormed c.code) (read : ViewsHaveTheirMembers c.code J views)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading Q)
    {m : Machine SourcePt} (denoted : CellsStandIn c env views den m)
    (positions : PositionReadsApart J (viewsAt c views m) (denotesAt c env den m)) :
    LaunchesFitIn c J (viewsAt c views m) (denotesAt c env den m) env m := by
  intro m₀ st f callers s' accs members cells next passed there mode pending frames row
  obtain ⟨start, rest⟩ := passed
  have site : AtSite c m₀ st f members cells next :=
    ⟨strand?_of_nodup (strandIds_nodup start) there, pending, mode, ⟨callers, frames⟩, s', accs, row⟩
  obtain ⟨s, here, ⟨_, _, entries⟩, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  subst listed
  rw [LaunchViews.viewsAt_atSite (c := c) (siteCode_sitesAnyStore c.code) views start rest site]
  obtain ⟨view, count, agree⟩ := read f.point s here
  obtain ⟨_, _, _, sound⟩ := formed s (List.mem_of_find?_eq_some here)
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
  · rw [count i]
    simp [SourceSite.launchCells]
  · obtain ⟨x, at', eq⟩ : ∃ x, (s.cells c.code.base.params c.code.base.source)[i]? = some x ∧
        ({ cell := Place.binding ((f.point.inside.map fun w => w.home f.act x.root).getD f.act) x.root,
           family := x.family } : Cell) = cl := by
      simpa [SourceSite.launchCells, List.getElem?_map, Option.map_eq_some_iff] using h
    have one : cl.places.elements = none := by rw [← eq]; rfl
    refine ⟨?_, fun k u hu cell => ?_⟩
    · subst cl
      obtain ⟨a, acc, same⟩ := agree i x at'
      have family := SourceSite.cells_family (List.mem_of_getElem? at')
      rw [acc]
      obtain ⟨root, how, fam⟩ := x
      have kind := CellBy.family_kind (h := how) (fam := fam) family
      have same : how.Agrees a := same
      cases how <;> cases a <;> cases fam <;> first | exact True.intro | exact kind | exact same
    · obtain ⟨q, place, same⟩ :=
        denoted m₀ st f members _ next ⟨start, rest⟩ site i cl h k u hu cell
      refine ⟨q, place, ?_⟩
      exact (Cell.namedBy_one positions one).mpr same

/-- Whether the judgment permits each listed site by the judges of the whole code. -/
def SiteCode.allPermitted (c : SiteCode) : Bool :=
  c.sites.all fun s => (s.members c.base.params c.base.source).any fun ms =>
    (s.view c.base.source (ms.map (·.1))).any (·.permits c.judges)

/-- The check of the listed sites permits every launch an execution can reach,
whichever sites the implementation takes: a launch is of a listed site, and its
view is the one checked. -/
theorem SiteCode.permittedLaunches {c : SiteCode} (ok : c.allPermitted = true) (env : Env)
    (start : Machine SourcePt) : PermittedLaunches c env c.judges c.launchView start := by
  intro m st f members cells next _ site _
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _⟩ := SiteCode.launch_row row
  have one := List.all_eq_true.mp ok s (List.mem_of_find?_eq_some here)
  obtain ⟨ms, made, one⟩ := (Option.any_eq_true _ _).mp one
  obtain ⟨v, view, permits⟩ := (Option.any_eq_true _ _).mp one
  have read : c.launchView f.point = v := by
    simp only [SiteCode.launchView, here, made, Option.getD_some, view]
  rw [read]
  exact permits

/-- `siteCode_launchesFitAt` after each step from a trace without a race. -/
theorem siteCode_launchesFit {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} (formed : SitesFormed c.code) (read : ViewsHaveTheirMembers c.code J views)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading Q) (denoted : CellsStandForThemselves c env views den)
    (positions : LaunchWordsApart c env J views den) :
    LaunchesFitTheirViews c env J views den :=
  fun w m src reach free step =>
    siteCode_launchesFitAt formed read den (denoted w m src reach free step)
      (positions w m src reach free step)

end Kernel
