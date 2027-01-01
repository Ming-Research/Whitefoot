module

public import Whitefoot.ReferenceExits
public import Whitefoot.FormedRows

/-!
# What a reference variable was last bound to is one of its listed targets (REF-1)

[REF-1] gives a reference variable the union of what every way to a statement
gives it. `ReferenceFlow.lean` computes that union by tables whose completeness
it does not assume, and `ReferenceExits.lean` proves of a code whose sites pass
the checks of `ReferenceChecks.lean` that what the last statement that bound a
variable gave it is listed at the point of each frame that runs. A variable can
also await the member that binds it, or be a member's unused copy of one that
another member binds; no frame reads either.

This file proves that the sites a source's code takes pass those checks
(`selectedReferences`): the selection asks them of the sites of one function
(`handsBack`), and no check of a site concerns those of another function. So in
every execution of an accepted source's code with its sites, a statement that
begins finds each variable it names bound to a target the judgment reads for it
(`boundIsListed`), the one a member's reading uses (`memberBoundIsListed`), and
a launch finds so each variable its members name (`launchBoundIsListed`).
-/

@[expose] public section


namespace Kernel

/-! ## The checks of one function, asked of the whole code -/

/-- A check that only concerns the sites of the function named holds of all. -/
private theorem all_named {sites group : List SourceSite} {name : String} {P : SourceSite → Bool}
    (whole : ∀ o ∈ sites, o.fn = name → o ∈ group) (other : ∀ o, o.fn ≠ name → P o = true)
    (ok : group.all P = true) : sites.all P = true :=
  List.all_eq_true.mpr fun o mem => by
    by_cases same : o.fn = name
    · exact List.all_eq_true.mp ok o (whole o mem same)
    · exact other o same

variable {c : FnReads} {w : RefFlow} {sites group : List SourceSite} {s : SourceSite}

private theorem untouched_all (whole : ∀ o ∈ sites, o.fn = c.f.name → o ∈ group) {m : SoloMember} {r : String}
    (ok : c.untouched group m r = true) : c.untouched sites m r = true := by
  unfold FnReads.untouched at ok ⊢
  obtain ⟨names, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨forms, launches⟩ := Bool.and_eq_true_iff.mp rest
  refine Bool.and_eq_true_iff.mpr ⟨names, Bool.and_eq_true_iff.mpr ⟨forms, all_named whole (fun o ne => ?_) launches⟩⟩
  simp only [bne_iff_ne.mpr ne, Bool.true_or]

private theorem siblingCopies_all (whole : ∀ o ∈ sites, o.fn = c.f.name → o ∈ group)
    (ok : c.siblingCopies group s = true) : c.siblingCopies sites s = true := by
  unfold FnReads.siblingCopies at ok ⊢
  refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
  have one := List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy
  rcases Bool.or_eq_true_iff.mp one with same | apart
  · exact Bool.or_eq_true_iff.mpr (.inl same)
  · exact Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun r hr =>
      untouched_all whole (List.all_eq_true.mp apart r hr)))

private theorem entryCopies_all (whole : ∀ o ∈ sites, o.fn = w.reads.f.name → o ∈ group)
    (ok : w.entryCopies group s = true) : w.entryCopies sites s = true := by
  unfold RefFlow.entryCopies at ok ⊢
  refine List.all_eq_true.mpr fun m hm => ?_
  have one := List.all_eq_true.mp ok m hm
  cases entry : w.memberEntry m with
  | none =>
    rw [entry] at one
    cases one
  | some n =>
    rw [entry, Option.any_some] at one
    rw [Option.any_some]
    refine List.all_eq_true.mpr fun r hr => ?_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp one r hr) with pass | old
    · exact Bool.or_eq_true_iff.mpr (.inl pass)
    · obtain ⟨unused, stable⟩ := Bool.and_eq_true_iff.mp old
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨untouched_all whole unused, stable⟩))

private theorem nestedOutputs_all (whole : ∀ o ∈ sites, o.fn = s.fn → o ∈ group)
    (ok : c.nestedOutputs group s = true) : c.nestedOutputs sites s = true :=
  all_named whole (fun o ne => by simp only [bne_iff_ne.mpr ne, Bool.true_or]) ok

private theorem nestedResume_all (whole : ∀ o ∈ sites, o.fn = s.fn → o ∈ group)
    (ok : c.nestedResume w group s = true) : c.nestedResume w sites s = true := by
  unfold FnReads.nestedResume at ok ⊢
  generalize (s.positions.getLast?.bind fun last =>
    (followingWith c.f.body last).map (stmtContinuation posInfo c.f last)) = next at ok ⊢
  cases next with
  | none => rfl
  | some next => exact all_named whole (fun o ne => by simp only [bne_iff_ne.mpr ne, Bool.true_or]) ok

/-- The sites that the selection takes pass every check of the table's proof. -/
theorem selectedReferences (base : SourceCodeK) (accepted : ∃ ty, sourceRejections base.params base.source ty = [])
    (texts : ReaderTexts base.params base.source) :
    ReferenceRun (siteCodeOf base) ∧ (siteCodeOf base).nestedResume = true := by
  have each : ∀ s ∈ (siteCodeOf base).sites, ∃ f, (siteCodeOf base).base.source.fn? s.fn = some f ∧
      let c := FnReads.of (siteCodeOf base).base.params (siteCodeOf base).base.source f
      let w := RefFlow.of c
      let sites := (siteCodeOf base).sites
      c.separateOutputs s = true ∧ c.siblingCopies sites s = true ∧
      (if w.closed then w.transfers s else s.solo.all fun m => (w.reads.outputs m).isEmpty) = true ∧
      (!w.closed || w.entryCopies sites s) = true ∧ c.nestedOutputs sites s = true ∧
      s.localEntries (siteCodeOf base).base.params (siteCodeOf base).base.source f = true ∧
      (s.form != .run || c.nestedResume w sites s) = true := by
    intro s mem
    obtain ⟨f, group, found, name, here, ok, whole⟩ :=
      sitesOf_handsBack (show s ∈ sitesOf base.params base.source from mem)
    have one := List.all_eq_true.mp ok s here
    obtain ⟨_, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨separate, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨copies, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨transfers, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨entries, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨nested, one⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨calls, resumes⟩ := Bool.and_eq_true_iff.mp one
    have whole' : ∀ o ∈ sitesOf base.params base.source, o.fn = f.name → o ∈ group :=
      fun o ho same => whole o ho (same.trans name)
    refine ⟨f, found, separate, siblingCopies_all whole' copies, transfers, ?_, nestedOutputs_all whole nested,
      calls, ?_⟩
    · rcases Bool.or_eq_true_iff.mp entries with open_ | entries
      · exact Bool.or_eq_true_iff.mpr (.inl open_)
      · refine Bool.or_eq_true_iff.mpr (.inr (entryCopies_all (fun o ho same => whole' o ho ?_) entries))
        rw [RefFlow.of_reads] at same
        exact same
    · rcases Bool.or_eq_true_iff.mp resumes with loop | resumes
      · exact Bool.or_eq_true_iff.mpr (.inl loop)
      · exact Bool.or_eq_true_iff.mpr (.inr (nestedResume_all whole resumes))
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨accepted, sitesFormed_of_sitesOf base, membersStayInRegion_of_sitesOf base, texts⟩,
    ?_, ?_⟩, ?_⟩
  all_goals
    refine List.all_eq_true.mpr fun s mem => ?_
    obtain ⟨f, found, separate, copies, transfers, entries, nested, calls, resumes⟩ := each s mem
    rw [found, Option.any_some]
  · exact separate
  · exact copies
  · exact transfers
  · exact entries
  · exact nested
  · exact calls
  · exact resumes

/-! ## Every execution -/

section Executions

variable (base : SourceCodeK) (accepted : ∃ ty, sourceRejections base.params base.source ty = [])
  (texts : ReaderTexts base.params base.source) {start : EntryStart} {received : start.Formed}
  {env : Env} {m : Machine SourcePt} {L : Ledger}

include accepted texts

/-- The last statement that bound a reference variable gave it one of its
listed targets [REF-1]: in every execution of an accepted source's code with
its derived sites, whatever its entry receives, at the point of every frame
that runs or goes on from there, for every variable that awaits no member and
is no unused copy (`RefersAsListed`). -/
theorem referencesFollowed (h : Followed ⟨siteCodeOf base, start, received⟩ env m L) (runs : m.ended = none) :
    RefersAsListed ⟨siteCodeOf base, start, received⟩ env m L :=
  have ok := selectedReferences base accepted texts
  ReferenceRun.listings ok.1 ok.2 h runs

/-- So where a statement of a running frame begins, once control has passed the
header that leads to it, the place each variable it names refers to is one that
the judgment reads for it (`RefFlow.targets`), or the judgment reads none. -/
theorem boundIsListed (h : Followed ⟨siteCodeOf base, start, received⟩ env m L)
    {t : Strand SourcePt} {g : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
    {ctl : Control SourcePt}
    (run : Launch.Running (⟨siteCodeOf base, start, received⟩ : Started SiteCode) env m t g fs store evs ctl)
    (runs : m.ended = none) (begins : g.point.phase = 0) (calls : ∀ a, g.point.caller ≠ some (.call a))
    {w : RefFlow} (flow : flowOf base.params base.source g.point = some w)
    (stands : ∃ t, stmtAt w.reads.f.body g.point.pos = some t) {r : String}
    (named : r ∈ usedRefs w.reads.f [g.point.pos]) :
    w.targets g.point.pos r = [none] ∨
      ((L.leave w g).now w.reads g.act r).target.place ∈ w.targets g.point.pos r := by
  have node : w.nodeAt g.point = (g.point.pos, 0) := by
    unfold RefFlow.nodeAt
    rw [begins, FlowRows.node_plain (by omega)]
    rfl
  have atNode := Ledger.listedAfterHeader (g := g) (L := L) (w := w) (r := r) fun closed =>
    ((referencesFollowed base accepted texts h runs).running h run calls
      (fun _ _ ten => by rw [begins] at ten; cases ten) flow closed r).resolve_right
      fun unused => (unused.excludes stands).1 named
  rw [node] at atNode
  exact atNode

/-- For each member, the table queried by `MemberCtx.placesAt` for an
outside reference that the statement names contains the last binding's place, or
gives no place. -/
theorem memberBoundIsListed (h : Followed ⟨siteCodeOf base, start, received⟩ env m L)
    {t : Strand SourcePt} {g : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
    {ctl : Control SourcePt}
    (run : Launch.Running (⟨siteCodeOf base, start, received⟩ : Started SiteCode) env m t g fs store evs ctl)
    (runs : m.ended = none) (begins : g.point.phase = 0) (calls : ∀ a, g.point.caller ≠ some (.call a))
    {f : SourceFn} (fn : base.source.fn? g.point.fn = some f)
    (stands : ∃ t, stmtAt f.body g.point.pos = some t) {r : String} (named : r ∈ usedRefs f [g.point.pos])
    (outer : List SoloMember) (member : SoloMember) (cells : List String)
    (within : List (List SoloMember)) (withheld : Withheld) (outside : (declaredInside member f).contains r = false) :
    let ctx := MemberCtx.of base.params base.source f outer member cells within withheld
    let targets := ctx.targetsAt (g.point.pos, 0) r
    targets = [none] ∨ ((L.leave ctx.flow g).now ctx.flow.reads g.act r).target.place ∈ targets := by
  let ctx := MemberCtx.of base.params base.source f outer member cells within withheld
  have same : ctx.targetsAt (g.point.pos, 0) r = ctx.flow.targets g.point.pos r := by
    have out : ctx.inner.contains r = false := outside
    unfold MemberCtx.targetsAt
    rw [out]
    rfl
  have flow : flowOf base.params base.source g.point = some ctx.flow := by
    unfold flowOf
    rw [fn]
    rfl
  have here : ctx.flow.reads.f = f := by
    show (RefFlow.of (FnReads.of base.params base.source f)).reads.f = f
    rw [RefFlow.of_reads]
    rfl
  dsimp only
  rw [same]
  exact boundIsListed base accepted texts h run runs begins calls flow (by rw [here]; exact stands)
    (by rw [here]; exact named)

/-- For every execution and every reference in the actual launch list,
the ledger's last binding gives a listed place or the list contains an
unresolved entry. This says nothing about the values held in storage. -/
theorem launchBoundIsListed (h : Followed ⟨siteCodeOf base, start, received⟩ env m L) {g : Frame SourcePt}
    (launch : LaunchingAt (c := (⟨siteCodeOf base, start, received⟩ : Started SiteCode)) env m g)
    {s : SourceSite} (site : (siteCodeOf base).siteAt g.point = some s)
    {x : String × List (Option ResolvedPlace)} (mem : x ∈ (siteCodeOf base).outerReferences s) :
    ∃ w, flowOf base.params base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        ((L.atLaunch base.params base.source g).now w.reads g.act x.1).target.place) :=
  have ok := selectedReferences base accepted texts
  ReferenceRun.Listings.launch (c := ⟨siteCodeOf base, start, received⟩)
    (ReferenceRun.listings ok.1 ok.2) h launch site mem

end Executions

-- The axioms the theorems depend on, printed where they are built.
#print axioms selectedReferences
#print axioms referencesFollowed
#print axioms boundIsListed
#print axioms memberBoundIsListed
#print axioms launchBoundIsListed

end Kernel
