module

public import Whitefoot.ConcurrencyProof.MemberSharedHandles
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.SafetyProof.SourceBirth
public import Whitefoot.SafetyProof.MemberOccurrence

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- A binding read uses the value at this cut, whether installed by
the launch or replaced by an earlier instruction. -/
theorem bindingRead {s : Store} {place : Place} {next : Held → Row SourcePt}
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (active : (y, 0) ∈ s.acts) {v : Held}
    (got : s.get? (Place.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v := by
  have live := FirstAccess.binding_there active x
  have read : s.get? (child.reached place) = some v := by
    rw [whereAt]
    exact got
  have full : s.holds (child.reached place) = true := by rw [Store.holds, read]; rfl
  have there : s.placeExists (child.reached place) = true := whereAt.symm ▸ live
  refine ⟨⟨there, fun _ => full, ?_, fun no => (no rfl).elim, fun _ eq => (nomatch eq), trivial⟩, read⟩
  intro _
  change ({ kind := .read, place := child.reached place } : Access).admitted _ = true
  rw [whereAt]
  rfl

theorem activeAt (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events) :
    (y, 0) ∈ s.acts := by
  have active : (y, 0) ∈ (ms (j+1)).store.acts := by
    rw [L.id]
    exact (batch.batch.installed.entry k.index _ (List.getElem?_eq_getElem L.index)).2.2.1
  have now := path.keeps (Q := fun u => (y, 0) ∈ u.acts) active fun move h => by
    rw [RowFormedStep.advance_acts move]
    exact h
  exact now

/-- This is the last installed value, even if two arguments share a name. -/
theorem installedRead (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    {place : Place} {s : Store} {events : List RowEvent} {next : Held → Row SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read place next) s events)
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (same : s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x))
    {v : Held} (got : (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root?
      (.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v := by
  have now := activeAt L batch path
  exact bindingRead x whereAt now (same.trans got)

/-- The local judgments still needed at the indexed frame. The control
condition is asked only at the actual finish cut. -/
def FrameInputs (code : Started SiteCode) (env : Env) (b : Machine SourcePt)
    (child : Strand SourcePt) (f : Frame SourcePt) : Prop :=
  RowReady child.reach (Code.rowAt code f.point f.act) b.store ∧
    ∀ t evs ctl, RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t evs →
      ControlReady env (b.afterRow child.id t evs) (tick child) f ctl

variable {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
  {m u b : Machine SourcePt} {s : StrandId}

/-- Keep the specified cut even for a launch at the endpoint. The
accesses of the committed step use exactly the child selected here. -/
theorem Edge.firstAt (edge : Edge code env J views m u b s y k)
    (run : RunTo code env ms p) (last : ms p = m) (lt : j < p)
    (cut : ms j = u) (post : ms (j+1) = b)
    (proved : J.obligations (((viewsAt code views m) k.origin k.site).member k.index) = .proved)
    (inputs : ∀ (t : Strand SourcePt) g es cs q, t.id = s →
      MemberLaunch code env ms p j t g es cs q y k → SourceBatch code u b t g es cs q →
      Layers code env J views ms p j y →
      J.obligations (((viewsAt code views m) k.origin k.site).member k.index) = .proved →
      ∀ child f, b.strand? y = some child → child.frames = [f] →
        FrameInputs code env b child f) :
    Layers code env J views ms p j y ∧
    ∃ t : Strand SourcePt, ∃ g es cs q child f n, t.id = s ∧
      MemberLaunch code env ms p j t g es cs q y k ∧ SourceBatch code u b t g es cs q ∧
      b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y, 0) ∧
      es[k.index]?.map Prod.fst = some f.point ∧ FirstRun code env b n y child f := by
  obtain ⟨layers, t, g, entries, cells, next, id, L, batch⟩ := edge.indexed ms p j run last lt cut post
  have chosen := List.getElem?_eq_getElem L.index
  have lookup := (batch.batch.children k.index _ chosen).2
  have key := L.id
  rw [cut] at key
  let d := (u.counts g.origin).started + k.index
  let a := entries[k.index]'L.index
  let z := Launch.childStrand t.id g.origin cells t.reach d a
  let frame := Launch.childFrame g.origin d a
  have here : b.strand? y = some z := by rw [key]; exact lookup
  have facts := inputs t g entries cells next id L batch layers proved z frame here rfl
  have ready : Prepared code env b y z frame :=
    ⟨HolderOrder.recording (edge.reached.tail (s := .strand s) edge.step), batch.batch.running,
      here, key.symm, key.symm, rfl, rfl, rfl, rfl, rfl, facts.1, facts.2⟩
  obtain ⟨n, done⟩ := firstRun ready
  exact ⟨layers, t, g, entries, cells, next, z, frame, n, id, L, batch, here, rfl,
    congrArg (fun o => (o, 0)) key.symm, by rw [chosen]; rfl, done⟩

/-- Only the view's arity is needed to recover the bar on this
member. No assumption on the coverage of later accesses is needed. -/
theorem Edge.unbarred (edge : Edge code env J views m u b s y k)
    (formed : SitesFormed code.code) (members : ViewsHaveTheirMembers code.code J views) :
    ((viewsAt code views m k.origin k.site).member k.index).barred J = false := by
  obtain ⟨ms, p, j, run, rfl, lt, rfl, rfl⟩ := edge.history
  have layers := (edge.indexed ms p j run rfl lt rfl rfl).1
  obtain ⟨_, _, g, entries, _, _, _, L, _, allowed, view, _⟩ :=
    layers y k edge.entry.listed edge.entry.chosen ⟨[], by simp⟩
  rw [view]
  refine SiteView.unbarred _ _ ?_ allowed L.index
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨site, here, ⟨_, _, args⟩, _⟩ := SiteCode.launch_row (c := code.code) row
  have shape := (members g.point site here).1
  obtain ⟨_, _, _, sound⟩ := formed site (List.mem_of_find?_eq_some here)
  unfold SourceSite.HasView at shape
  cases form : site.form with
  | run =>
    simp only [form] at shape args sound
    obtain ⟨_, eq, length⟩ := shape
    have two := sound.1
    have count : entries.length = site.count := by
      rw [mapM_ok_length args]
      simp [SourceSite.positions]
    have many : site.count ≠ 1 := by omega
    rw [eq]
    simp [SiteView.fitsLaunch, length, count, many]
  | loop | certified =>
    simp only [form] at shape
    obtain ⟨_, eq⟩ := shape
    rw [eq]
    rfl

/-- Use the original execution through the birth to read the waiting
judgment. Execution of the prefix is derived from its advances. -/
theorem Edge.noWait {ty : SourceTyping} (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (formed : SitesFormed code.code) (members : ViewsHaveTheirMembers code.code J views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {ctl : Control SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t events) :
    ctl.waits = false := by
  obtain ⟨st, g, found, _, _, mode, pending, _, stack, origin, _⟩ := edge.entry.ready
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain rfl := (List.cons.inj (frames.symm.trans stack)).1
  cases waits : ctl.waits with
  | false => rfl
  | true =>
    have passed : PassesThrough code env m b :=
      ⟨edge.reached.tail (s := .strand s) edge.step, edge.suffix⟩
    have may := siteCode_waitingRowsIn (c := code) checks tells m b _ _ [] t events ctl y k
      passed (List.mem_of_find?_eq_some lookup) mode pending frames
      ((CutRow.path_runs path).trans (by rw [execRow])) waits edge.entry.listed
      (by rw [origin]; exact ⟨[], by simp⟩)
    have bar := edge.unbarred formed members
    simp [Member.barred, may] at bar

theorem ReadyAt.read {P : Type} {r : StrandReach} {place : Place} {t : Store} {next : Held → Row P}
    (defined : ({kind := .read, place := place.redirectBy r.redirect} : Access).defined
      t r.holding = true) : ReadyAt r t (.read place next) := by
  obtain ⟨both, allowed⟩ := Bool.and_eq_true_iff.mp defined
  obtain ⟨live, full⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨live, fun _ => full, fun _ => allowed, fun no => (no rfl).elim,
    fun _ eq => (nomatch eq), trivial⟩

theorem ReadyAt.write {P : Type} {r : StrandReach} {place : Place} {v : Held} {t : Store} {next : Row P}
    (defined : ({kind := .write, place := place.redirectBy r.redirect} : Access).defined
      t r.writeHolding = true) (fits : FitsWrite t (place.redirectBy r.redirect) v) :
    ReadyAt r t (.write place v next) := by
  obtain ⟨both, allowed⟩ := Bool.and_eq_true_iff.mp defined
  refine ⟨(Bool.and_eq_true_iff.mp both).1, fun no => (no rfl).elim,
    fun eq => (nomatch eq), fun _ => allowed, ?_, trivial⟩
  intro w eq
  cases eq
  exact fits

/-- The actual prefix keeps bindings in live activations. A successful
lookup therefore also proves existence below a changed root. -/
theorem Edge.placeAt (edge : Edge code env J views m u b s y k)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store row t events)
    {dest : Place} {h : Held} (value : t.get? dest = some h) :
    t.placeExists dest = true ∧ t.holds dest = true := by
  have reach := edge.reached.tail (s := .strand s) edge.step
  have bound := path.boundAt (FrameStep.inv_reaches reach (FrameStep.inv_start code)).bound
  exact ⟨StorePut.existsOfGet bound value, by rw [Store.holds, value]; rfl⟩

theorem Edge.readAt (edge : Edge code env J views m u b s y k)
    {place : Place} {next : Held → Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.read place next) t events)
    {h : Held} (value : t.get? (child.reached place) = some h)
    (allowed : ({kind := .read, place := child.reached place} : Access).admitted child.reach.holding = true) :
    ReadyAt child.reach t (.read place next) ∧ t.get? (child.reached place) = some h := by
  obtain ⟨live, full⟩ := edge.placeAt path value
  exact ⟨⟨live, fun _ => full, fun _ => allowed,
    fun no => (no rfl).elim, fun _ eq => (nomatch eq), trivial⟩, value⟩

theorem Edge.consumeAt (edge : Edge code env J views m u b s y k)
    {place : Place} {next : Held → Row SourcePt} {mark : Bool} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.consume place next mark) t events)
    {h : Held} (value : t.get? (child.reached place) = some h)
    (allowed : ({kind := .consume, place := child.reached place, updateTarget := mark} : Access).admitted
      child.writes = true) :
    ReadyAt child.reach t (.consume place next mark) := by
  obtain ⟨live, full⟩ := edge.placeAt path value
  exact ⟨live, fun _ => full, fun eq => (nomatch eq), fun _ => allowed, fun _ eq => (nomatch eq), trivial⟩

theorem Edge.claimAt (edge : Edge code env J views m u b s y k)
    {place : Place} {next : Held → Row SourcePt} {update : Held → Option Held}
    {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.claim place update next) t events)
    {old : Held} (value : t.get? (child.reached place) = some old)
    (allowed : ({kind := .write, place := child.reached place, claim := true} : Access).admitted
      child.writes = true)
    (fits : ∀ v, update old = some v → FitsWrite t (child.reached place) v) :
    ReadyAt child.reach t (.claim place update next) :=
  ⟨(edge.placeAt path value).1, fun no => (no rfl).elim, fun eq => (nomatch eq),
    fun _ => allowed, fun _ eq => (nomatch eq), old, value, fits⟩

/-- A claim may change the object's record, but cannot make the count
of an object with a stored handle zero before the share control. -/
theorem Edge.shareCount (edge : Edge code env J views m u b s y k)
    {place : Place} {o : ObjId} (held : b.store.get? place = some (.owned (.handle o)))
    (t : Store) (events : List RowEvent) :
    ∃ ob, (b.afterRow y t events).obj? o = some ob ∧ ob.handles ≠ 0 := by
  obtain ⟨ms, p, j, run, last, lt, cut, post⟩ := edge.history
  obtain ⟨_, _, _, _, _, _, _, _, batch⟩ := edge.indexed ms p j run last lt cut post
  have resources := batch.batch.resources
  obtain ⟨ob, found, pos⟩ := MemberSharedHandles.place_counted (o := o) (p := place)
    resources.counted resources.live (decide_eq_true held)
  have same := FrameSample.afterRow_handles b y t events o
  rw [found, Option.map_some] at same
  obtain ⟨now, here, eq⟩ := Option.map_eq_some_iff.mp same
  refine ⟨now, here, fun zero => pos ?_⟩
  apply eq_of_beq
  rw [← eq, zero]
  rfl

end Kernel.MemberEntry
