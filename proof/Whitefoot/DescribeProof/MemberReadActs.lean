module

public import Whitefoot.DescribeProof.MemberReadOrigins
public import Whitefoot.DescribeProof.MemberHeld
public import Whitefoot.ConcurrencyProof.JoinLaunch

/-!
# Allocation before a launch

A name in a saved entry or opening may outlive its activation. Use the
allocation bound from the machine that supplied it, carried to the launching
machine. An exchange only moves names of live activations.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs FrameStep

variable {m u : Machine SourcePt} {c : SiteCode} {b : Started SiteCode} {env : Env}

theorem Located.unframed (h : Located c m) {a : ActId} (gone : ∀ base, ¬ Family m base a) (n : String) :
    viewNames m.running (.binding a n) = .binding a n := by
  suffices ∀ xs : Members, xs ⊆ m.running → viewNames xs (.binding a n) = .binding a n from
    this _ (List.Subset.refl _)
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro sub
    obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp (sub List.mem_cons_self)
    obtain ⟨base, homes⟩ := running_homes (h.stack s hs) mem
    have away : ∀ {d e}, AtBase s.frames d e → a ≠ e := by
      rintro d e here rfl
      exact gone d ⟨s, hs, here⟩
    have stay : x.2.exchange x.1 (.binding a n) = .binding a n := by
      simp only [MemberAt.exchange, swapOwner, ite_eq_right (away base), ite_eq_right (away (homes n).base)]
    change viewNames xs (x.2.exchange x.1 _) = _
    rw [stay]
    exact ih fun _ hx => sub (List.mem_cons_of_mem _ hx)

theorem Located.absent (h : Located c m) {a : ActId} (gone : a ∉ m.store.acts) (n : String) :
    viewNames m.running (.binding a n) = .binding a n := by
  apply h.unframed
  rintro base ⟨s, hs, f, hf, rfl, _⟩
  exact gone (h.inv.alive s hs _ (owned_frame hf))

theorem runningPreimage (xs : Members) (r : Root) : ∃ q, viewNames xs q = r := by
  induction xs with
  | nil => exact ⟨r, rfl⟩
  | cons x xs ih =>
    obtain ⟨q, eq⟩ := ih
    refine ⟨x.2.exchange x.1 q, ?_⟩
    simp only [viewNames, Function.comp_apply, MemberAt.exchange, swapOwner_twice, eq]

private theorem names (g : Root → Root) (v : Held) :
    (v.renamed g).rootsNamed = v.rootsNamed.map g := by
  cases v <;> simp [Held.renamed, Held.rootsNamed, Place.renamed, Function.comp_def]

theorem Located.viewedTargets (h : Located c m) (old : TargetsAllocated m)
    {r : Root} {v : Held} (get : (m.asStatements c).store.root? r = some v) : Numbered m v := by
  unfold Machine.asStatements at get
  split at get
  · exact old _ _ get
  obtain ⟨q, rfl⟩ := runningPreimage m.running r
  change (m.store.renamed (viewNames m.running)).root? _ = _ at get
  rw [Store.root?_renamed (viewNames_injective _)] at get
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp get
  intro a n mem
  by_cases live : a ∈ m.store.acts
  · exact h.inv.inv.acts _ live
  rw [names] at mem
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
  have same := viewNames_injective m.running _ _ (eq.trans (h.absent live n).symm)
  exact old q w hw a n (same ▸ hp)

private theorem referred {store : Store} (ok : ∀ r v, store.root? r = some v → Numbered m v)
    {act : ActId} {x : String} {p : Place} (hit : referredPlace store act x = some p)
    {a : ActId} {n : String} (root : p.root = .binding a n) : Allocated m a := by
  have held : ∀ v, store.get? (Place.binding act x) = some v → Numbered m v :=
    fun v hv => ok _ v hv
  unfold referredPlace at hit
  split at hit
  · rename_i found
    cases hit
    apply held _ found a n
    rw [← root]
    exact List.mem_cons_self
  · rename_i found
    cases hit
    apply held _ found a n
    rw [← root]
    exact List.mem_cons_self
  · cases hit

private theorem along {prior : ReadOrigins.History} (ex : Execution b env (m :: prior)) :
    Reaches b env (Machine.start b) m ∧
      ∀ t ∈ m :: prior, Reaches b env (Machine.start b) t ∧ Reaches b env t m := by
  induction prior generalizing m with
  | nil =>
    change m = Machine.start b at ex
    subst m
    refine ⟨.refl _, fun t ht => ?_⟩
    cases List.mem_singleton.mp ht
    exact ⟨.refl _, .refl _⟩
  | cons z zs ih =>
    obtain ⟨⟨src, step⟩, earlier⟩ := (show (∃ src, stepAt b env z src = some m) ∧
      Execution b env (z :: zs) from ex)
    obtain ⟨reach, all⟩ := ih earlier
    refine ⟨reach.tail step, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨reach.tail step, .refl _⟩
    exact ⟨(all t ht).1, (all t ht).2.tail step⟩

private theorem carry {a : ActId} (path : Reaches b env m u)
    (ra : Reaches b env (Machine.start b) m) (bound : Allocated m a) : Allocated u a := by
  induction path with
  | refl => exact bound
  | step _ _ _ _ step _ ih =>
    exact ih (ra.tail step) (FrameReach.allocated_grows (FrameReach.struct_reaches ra).inv step bound)

theorem readAllocated {ty : SourceTyping} {prior : ReadOrigins.History}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env m) (ex : Execution b env (m :: prior)) (ordered : NoneTaken m)
    {R : Reader} {src : SourceProgram} {s : StrandId} {f : Frame SourcePt}
    (live : f.readAct ∈ m.store.acts) {a : ActId} {n : String}
    (read : R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f (.binding a n)) :
    Allocated m a := by
  obtain ⟨reach, all⟩ := along ex
  rcases ReadOrigins.selected read with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨p, ⟨t, ht, x, hit⟩, root⟩
  · cases eq
    exact (FrameReach.struct_reaches reach).inv.acts _ live
  · cases eq
  change t ∈ (m :: prior).map (Machine.asStatements b.code) at ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  obtain ⟨ra, rest⟩ := all v hv
  have loc := located accepts formed texts once ra (ordered.before ra rest)
  have old := allocatedTargets entry (MemberRestriction.localRows rest rows) ra
  have bound : Allocated v a := referred (fun _ _ get => loc.viewedTargets old get) hit root
  exact carry rest ra bound

open ViewedArrivals

theorem Located.launchLive (h : Located c m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready (m.asStatements c) s f) (run : c.launchesRun f.point = true) :
    f.readAct ∈ m.store.acts := by
  unfold SiteCode.launchesRun at run
  cases found : c.siteAt f.point with
  | none => rw [found] at run; cases run
  | some site =>
    rw [found] at run
    have form : site.form = .run := beq_iff_eq.mp run
    have hs : site ∈ c.sites := List.mem_of_find?_eq_some found
    have some_ : c.sites.isEmpty = false := by
      cases all : c.sites with
      | nil => rw [all] at hs; cases hs
      | cons _ _ => rfl
    obtain ⟨g, raw, _, rfl⟩ := ready_viewed some_ ready
    change c.siteAt (g.point.asStatement _) = _ at found
    rw [siteAt_viewed] at found
    have plain := (RunLaunches.site_point found form).2.2.2.2
    obtain ⟨_, x, hx, _, _, _, fs, head⟩ := raw
    have mem := List.mem_of_find?_eq_some hx
    have top : g ∈ x.frames := by rw [head]; exact List.mem_cons_self
    obtain ⟨z, hz, act, _⟩ := (locations (h.stack x mem) top).1
    rw [frame_reads]
    change g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act) ∈ _
    rw [plain]
    change reaching g.point.inside g.act ∈ _
    rw [← act]
    exact h.inv.alive x mem _ (owned_frame hz)

private theorem viewedActs (c : SiteCode) (t : Machine SourcePt) :
    (t.asStatements c).store.acts = t.store.acts := by
  unfold Machine.asStatements
  split <;> rfl

theorem outsideEntries (h : Located c m) {from_ : StepSource} (step : stepAt b env m from_ = some u)
    {o : StrandId} {es : Launch.Entries SourcePt} (installed : Launch.Installed m u o false es [] m.store)
    {a : ActId} (bound : Allocated m a) (n : String) :
    ∀ j, j < es.length → ∀ name : String,
      (Place.binding a n).root ≠ .binding (o ++ [(m.counts o).started + j], 0) name := by
  intro j hj name eq
  have same := (Root.binding.inj eq).1
  subst a
  have fresh := installed.entry j es[j] (List.getElem?_eq_getElem hj)
  exact ((stepAt_rel h.inv.inv step).numbered _ fresh.2.2.1).elim fresh.2.1 (fun no => no bound)

/-- At an old physical root the launch does not change the value. -/
theorem installedRoot (h : Located c m) {from_ : StepSource} (step : stepAt b env m from_ = some u)
    {o : StrandId} {es : Launch.Entries SourcePt} (installed : Launch.Installed m u o false es [] m.store)
    {q : Root} (bound : ∀ a n, q = .binding a n → Allocated m a) :
    u.store.root? q = m.store.root? q := by
  have away : ∀ j, j < es.length → ∀ name : String,
      q ≠ .binding (o ++ [(m.counts o).started + j], 0) name := by
    intro j hj name eq
    exact outsideEntries h step installed (bound _ _ eq) name j hj name rfl
  let p : Place := ⟨q, []⟩
  have agrees := installed.agrees p away
  exact (agrees.2 p (by simp [Place.covers, p])).symm

/-- The old and new physical slots may differ. Compare their values under
the two readings, including all the references inside a range. -/
theorem viewedRoot (some_ : c.sites.isEmpty = false) {r q q' : Root}
    (before : viewNames m.running q = r) (after : viewNames u.running q' = r)
    (same : u.store.root? q' = m.store.root? q)
    (targets : ∀ v, m.store.root? q = some v → ∀ t ∈ v.rootsNamed,
      viewNames u.running t = viewNames m.running t) :
    (u.asStatements c).store.root? r = (m.asStatements c).store.root? r := by
  have old := Store.root?_renamed (viewNames_injective m.running) m.store q
  have new := Store.root?_renamed (viewNames_injective u.running) u.store q'
  rw [before] at old
  rw [after, same] at new
  simp only [Machine.asStatements, some_, Bool.false_eq_true, ↓reduceIte, Machine.asSource, old, new]
  cases hit : m.store.root? q with
  | none => rfl
  | some v => exact congrArg some (Held.renamed_agree (targets v hit))

theorem launchActs {ty : SourceTyping} {prior : ReadOrigins.History}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env m) (ex : Execution b env (m :: prior)) (ordered : NoneTaken m)
    {R : Reader} {src : SourceProgram} {s : StrandId} {f : Frame SourcePt}
    (ready : Ready (m.asStatements b.code) s f) (run : b.code.launchesRun f.point = true)
    {from_ : StepSource} (step : stepAt b env m from_ = some u)
    {o : StrandId} {es : Launch.Entries SourcePt} (installed : Launch.Installed m u o false es [] m.store) :
    ∀ a n, R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f (.binding a n) →
      (a ∈ (u.asStatements b.code).store.acts ↔ a ∈ (m.asStatements b.code).store.acts) := by
  intro a n read
  rw [viewedActs, viewedActs]
  have h := located accepts formed texts once (newest_reached ex) ordered
  have bound := readAllocated accepts formed texts once entry rows ex ordered (h.launchLive ready run) read
  have away := outsideEntries h step installed bound n
  have eq := (installed.agrees _ away).1
  have same : m.store.acts.contains a = u.store.acts.contains a := by
    simpa [Store.placeExists, Store.rootExists, Place.binding] using eq
  rw [← List.contains_iff_mem, ← List.contains_iff_mem, same]

#print axioms installedRoot
#print axioms viewedRoot
#print axioms readAllocated
#print axioms launchActs

end Kernel.DescribeProof.MemberStacks
