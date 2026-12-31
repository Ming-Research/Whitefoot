module

public import Whitefoot.DescribeProof.MemberReadActs
public import Whitefoot.ConcurrencyProof.CellRuns
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.SourceLaunches

/-!
# The two steps at a run's first statement

Recover the launching row from a change to the ready strand. No arrival
or readiness of the resulting machine is assumed. In the installation
case keep the ordered list of actual arguments and the continuation.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ViewedArrivals ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {f g : Frame SourcePt} {from_ : StepSource}

/-- A change to a ready strand comes from its own step, including the
preparation and installation turns of a run. -/
theorem ownTurn (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m from_ = some u) (ready : Ready m s g)
    (changed : u.strand? s ≠ m.strand? s) : stepBy b env m s = some u := by
  obtain ⟨_, x, hx, _, _, mode, _⟩ := ready
  have mine : from_.concerns = s := by
    by_cases other : from_.concerns = s
    · exact other
    have missing := ((frameRecords (Started SiteCode) SourcePt b env m u from_ reach step).1
      s (Ne.symm other) changed).1
    rw [hx] at missing
    cases missing
  cases from_ with
  | strand t =>
    have same : t = s := mine
    subst t
    exact step
  | host t =>
    have same : t = s := mine
    subst t
    obtain ⟨y, _, _, _, _, _, _, hy, _, waiting, _⟩ := Strands.stepAt_host step
    cases hx.symm.trans hy
    rw [mode] at waiting
    cases waiting
  | terminate =>
    simp only [stepAt] at step
    split at step
    · unfold terminateStep at step
      split at step
      · split at step
        · cases step
          exact False.elim (changed rfl)
        · cases step
      · cases step
    · cases step

structure RunTurn (b : Started SiteCode) (env : Env) (m u : Machine SourcePt)
    (s : StrandId) (f g : Frame SourcePt) (x : Strand SourcePt) (fs : Frames)
    (site : SourceSite) (fn : SourceFn) (es : Launch.Entries SourcePt) (next : SourcePt) : Prop where
  view : f = g.asStatement (viewNames m.running)
  id : x.id = s
  atSite : b.code.siteAt g.point = some site
  form : site.form = .run
  body : b.code.base.source.fn? site.fn = some fn
  prepared : site.ready fn g.point = true
  entries : site.positions.mapM
    (siteMember b.code.base.params b.code.base.source site fn g.point.inside g.act g.point.refs) = .ok es
  running : Launch.Running b env m x g fs m.store []
    (.overlap es (site.launchCells b.code.base.params b.code.base.source g.point g.act) next)
  continuation : next.inside = g.point.inside
  choice : env.overlap g.origin (m.counts g.origin).sites = false
  step : stepBy b env m x.id = some u

theorem runTurn (h : Located b.code m) (formed : SitesFormed b.code)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m from_ = some u)
    (ordered : NoneTaken u) (ready : Ready (m.asStatements b.code) s f)
    (run : b.code.launchesRun f.point = true) (changed : u.strand? s ≠ m.strand? s) :
    (u.asStatements b.code).store = (m.asStatements b.code).store ∨
      ∃ g x fs site fn es next, RunTurn b env m u s f g x fs site fn es next := by
  obtain ⟨site, at_, form⟩ : ∃ site, b.code.siteAt f.point = some site ∧ site.form = .run := by
    unfold SiteCode.launchesRun at run
    cases found : b.code.siteAt f.point with
    | none => rw [found] at run; cases run
    | some site =>
      rw [found] at run
      exact ⟨site, rfl, beq_iff_eq.mp run⟩
  have hs : site ∈ b.code.sites := List.mem_of_find?_eq_some at_
  have some_ : b.code.sites.isEmpty = false := by
    cases all : b.code.sites with
    | nil => rw [all] at hs; cases hs
    | cons _ _ => rfl
  obtain ⟨fn, body, _, shape⟩ := formed site hs
  simp only [form] at shape
  obtain ⟨rest, first⟩ := SiteEdges.positions_cons shape.1 shape.2.1
  obtain ⟨g, raw, _, rfl⟩ := ready_viewed some_ ready
  change b.code.siteAt (g.point.asStatement _) = _ at at_
  rw [siteAt_viewed] at at_
  have own := ownTurn reach step raw changed
  obtain ⟨live, x, found, active, pending, mode, fs, head⟩ := raw
  cases prepared : site.ready fn g.point with
  | false =>
    obtain ⟨store, runs, _⟩ := preparation (g := g) h ⟨live, x, found, active, pending, mode, fs, head⟩
      found at_ form body prepared own
    left
    simp only [Machine.asStatements, some_, Bool.false_eq_true, ↓reduceIte, Machine.asSource, store, runs]
  | true =>
    right
    have id := StepWalk.found_id found
    obtain ⟨_, _, rawStep⟩ := stepBy_next own
    obtain ⟨_, _, room⟩ := stepStrand_next_shape rawStep
    obtain ⟨store, evs, ctl, row⟩ := Varied.row_of_step rawStep found mode pending head
    have rowAt : (Code.rowAt b g.point g.act : Row SourcePt) =
        siteRow b.code.base.params b.code.base.source site g.point g.act :=
      RunLaunches.rowAt_site at_ g.act
    have ran := row
    rw [rowAt] at ran
    simp only [siteRow, body, form, prepared, ↓reduceIte] at ran
    split at ran
    · cases ran
    rename_i es ok
    split at ran
    · cases ran
    simp only [execRow] at ran
    cases ran
    have byId : stepBy b env m x.id = some u := by rw [id]; exact own
    have here : m.strand? x.id = some x := by rw [id]; exact found
    refine ⟨g, x, fs, site, fn, es, _, rfl, id, at_, form, body, prepared, ok,
      ⟨live, here, active, room, pending, mode, head, row⟩, (back_inside _ rfl).1, ?_, byId⟩
    apply Bool.eq_false_iff.mpr
    intro taken
    obtain ⟨_, batch, _, all, _⟩ := (Launch.takenExact
      ⟨live, here, active, room, pending, mode, head, row⟩ taken byId).batch
    have pos : 0 < es.length := by rw [mapM_ok_length ok, first]; simp
    have record := Launch.recordAt g.origin (m.counts g.origin).sites true
      ((Launch.prepare m x.id g.origin m.store []).counts g.origin).started 0 es.length 0 pos
    have no := ordered _ (by rw [all, batch.members]; exact List.mem_append_right _ (List.mem_of_getElem? record))
    cases no

theorem runActs {ty : SourceTyping} {prior : ReadOrigins.History}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env m) (ex : Execution b env (m :: prior))
    {R : Reader} {src : SourceProgram} (step : stepAt b env m from_ = some u) (ordered : NoneTaken u)
    (ready : Ready (m.asStatements b.code) s f) (run : b.code.launchesRun f.point = true)
    (changed : u.strand? s ≠ m.strand? s) :
    ∀ a n, R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f (.binding a n) →
      (a ∈ (u.asStatements b.code).store.acts ↔ a ∈ (m.asStatements b.code).store.acts) := by
  have reach := newest_reached ex
  have before := ordered.before reach (.step _ _ _ from_ step (.refl _))
  have h := located accepts formed texts once reach before
  rcases runTurn h formed reach step ordered ready run changed with eq | ⟨_, _, _, _, _, _, _, turn⟩
  · rw [eq]
    exact fun _ _ _ => Iff.rfl
  have installed := (Launch.orderedLaunch (Launch.reachedValid reach) turn.running turn.choice turn.step).1
  exact launchActs accepts formed texts once entry rows ex before ready run step installed

#print axioms ownTurn
#print axioms runTurn
#print axioms runActs

end Kernel.DescribeProof.MemberStacks
