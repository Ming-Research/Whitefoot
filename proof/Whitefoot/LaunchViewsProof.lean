module

public import Whitefoot.LaunchRecords
public import Whitefoot.SafetyMachine
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.RaceByEvents
public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The launches a machine records

Proofs about `Machine.launches` and the views read through it
(`LaunchViews.lean`), for every code. A step records a launch exactly where
its strand stands at an overlap site (`stepAt_launches`). So a recorded site
has one point (`launches_fresh`), its installation determines the lookup
(`sitePoint_recorded`), and it is the point of a frame that launched it on the
way (`sitePoint_site`, `launched_exists`). Where a row's launch does not
depend on the store, a site has its point from the machine at which a frame
stands at it to every later one (`sitePoint_atSite`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace LaunchViews

open EndOf ReadyArrivalsProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env}

/-- Each member of a reached machine is of a site whose launch is recorded. -/
theorem members_recorded {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ x ∈ m.members, ∃ pt, ((x.2.origin, x.2.site), pt) ∈ m.launches := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => ∀ x ∈ m.members, ∃ pt, ((x.2.origin, x.2.site), pt) ∈ m.launches)
    (fun x hx => absurd hx List.not_mem_nil) ?_ reach
  intro m m' src _ old step x hx
  rcases stepAt_launches step with ⟨same, _, members⟩ | ⟨_, f, _, _, _, _, _, new⟩
  · rw [members] at hx
    rw [same]
    exact old x hx
  · rw [new.launches]
    rcases new.members x hx with hx | ⟨origin, site⟩
    · obtain ⟨pt, mem⟩ := old x hx
      exact ⟨pt, List.mem_cons_of_mem _ mem⟩
    · exact ⟨f.point, by rw [origin, site]; exact List.mem_cons_self⟩

/-! ## A frame that stands at a site -/

theorem strandPoint_of_atSite {m : Machine P} {st : Strand P} {f : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st f members cells next) : st.sitePoint? c m f.origin = some f.point := by
  obtain ⟨_, hp, hmode, ⟨callers, hf⟩, store, evs, hx⟩ := site
  unfold Strand.sitePoint?
  simp only [hp, hmode, hf, hx, ↓reduceIte]

theorem atSite_of_strandPoint {m : Machine P} {st : Strand P} {o : StrandId} {pt : P}
    (hst : m.strand? st.id = some st) (h : st.sitePoint? c m o = some pt) :
    ∃ f members cells next, AtSite c m st f members cells next ∧ f.origin = o ∧ f.point = pt := by
  unfold Strand.sitePoint? at h
  cases hp : st.pending with
  | cons p ps => simp [hp] at h
  | nil =>
    cases hmode : st.mode with
    | run =>
      cases hf : st.frames with
      | nil => simp [hp, hmode, hf] at h
      | cons f callers =>
        simp only [hp, hmode, hf] at h
        split at h
        · rename_i origin
          split at h
          · rename_i store evs members cells next hx
            cases h
            exact ⟨f, members, cells, next, ⟨hst, hp, hmode, ⟨callers, hf⟩, store, evs, hx⟩, origin, rfl⟩
          · cases h
        · cases h
    | _ => simp [hp, hmode] at h

private theorem findSome?_unique {A B : Type} {g : A → Option B} {b : B} {a : A} :
    ∀ {l : List A}, (∀ x ∈ l, ∀ y, g x = some y → y = b) → a ∈ l → g a = some b → l.findSome? g = some b
  | [], _, mem, _ => absurd mem List.not_mem_nil
  | x :: l, only, mem, here => by
    rw [List.findSome?_cons]
    cases hx : g x with
    | some y => rw [only x List.mem_cons_self y hx]
    | none =>
      rcases List.mem_cons.mp mem with eq | mem
      · rw [← eq, here] at hx
        cases hx
      · exact findSome?_unique (fun z hz => only z (List.mem_cons_of_mem _ hz)) mem here

/-- Two strands of a reached machine that stand at sites in one origin are
one, and stand at one frame. -/
theorem atSite_unique {m : Machine P} (reach : Reaches c env (Machine.start c) m)
    {st st' : Strand P} {f f' : Frame P} {members members' : List (P × List (String × Held))}
    {cells cells' : List Cell} {next next' : P} (site : AtSite c m st f members cells next)
    (site' : AtSite c m st' f' members' cells' next') (one : f.origin = f'.origin) : st = st' ∧ f = f' := by
  obtain ⟨hst, _, _, ⟨callers, hf⟩, _⟩ := site
  obtain ⟨hst', _, _, ⟨callers', hf'⟩, _⟩ := site'
  have id : st.id = st'.id := StrandOrigins.originsApart reach hst hst'
    (by rw [hf]; exact List.mem_cons_self) (by rw [hf']; exact List.mem_cons_self) one
  rw [id, hst'] at hst
  cases hst
  rw [hf] at hf'
  cases hf'
  exact ⟨rfl, rfl⟩

/-- A site a frame stands at has that frame's point. -/
theorem sitePoint_ready {m : Machine P} (reach : Reaches c env (Machine.start c) m)
    {st : Strand P} {f : Frame P} {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st f members cells next) :
    m.sitePoint? c f.origin (m.counts f.origin).sites = some f.point := by
  unfold Machine.sitePoint?
  have fresh : m.launches.find? (·.1 == (f.origin, (m.counts f.origin).sites)) = none := by
    rw [List.find?_eq_none]
    intro x hx eq
    have eq : x.1 = (f.origin, (m.counts f.origin).sites) := by simpa using eq
    have old := (launches_fresh reach).1 x hx
    rw [eq] at old
    exact Nat.lt_irrefl _ old
  rw [fresh]
  simp only [↓reduceIte]
  refine findSome?_unique ?_ (List.mem_of_find?_eq_some site.1) (strandPoint_of_atSite site)
  intro st' hst' pt here
  obtain ⟨f', _, _, _, site', origin, point⟩ :=
    atSite_of_strandPoint (strand?_of_nodup (strandIds_nodup reach) hst') here
  rw [← point, (atSite_unique reach site site' origin.symm).2]

/-- A step of another source leaves a strand that stands at a site as it is. -/
theorem atSite_kept {m m' : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    {st : Strand P} {f : Frame P} {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st f members cells next) (step : stepAt c env m src = some m')
    (other : src ≠ .strand st.id) : m'.strand? st.id = some st := by
  obtain ⟨hst, _, hmode, _⟩ := site
  have away : st.id ≠ src.concerns → m'.strand? st.id = some st := by
    intro ne
    by_cases same : m'.strand? st.id = m.strand? st.id
    · exact same.trans hst
    · have gone := ((FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).strands
        st.id ne same).1
      rw [hst] at gone
      cases gone
  cases src with
  | strand s => exact away fun eq => other (by rw [eq]; rfl)
  | host s =>
    by_cases eq : st.id = s
    · subst eq
      simp only [stepAt] at step
      split at step
      · simp [produceStep, hst, hmode] at step
      · cases step
    · exact away eq
  | terminate =>
    simp only [stepAt] at step
    split at step
    · simp only [terminateStep] at step
      split at step
      · split at step
        · cases step
          exact hst
        · cases step
      · cases step
    · cases step

/-- Where a row's launch does not depend on the store, a site has the point of
the frame that stands at it, at every later machine: before its launch, by the
frame, and after it, by the record. -/
theorem sitePoint_atSite (any : SitesAnyStore (P := P) c) {m n : Machine P} (path : Reaches c env m n) :
    Reaches c env (Machine.start c) m → ∀ {st : Strand P} {f : Frame P}
      {members : List (P × List (String × Held))} {cells : List Cell} {next : P},
      AtSite c m st f members cells next → n.sitePoint? c f.origin (m.counts f.origin).sites = some f.point := by
  induction path with
  | refl m =>
    intro reach _ _ _ _ _ site
    exact sitePoint_ready reach site
  | step m m' n src step rest ih =>
    intro reach st f members cells next site
    have reach' := reach.tail step
    by_cases own : src = .strand st.id
    · subst own
      refine sitePoint_recorded (Lineage.append reach' rest) (launches_kept rest _ ?_)
      rw [(launch_recorded site step).launches]
      exact List.mem_cons_self
    · have there := atSite_kept reach site step own
      have site' : AtSite c m' st f members cells next := by
        obtain ⟨_, hp, hmode, hf, _, _, hx⟩ := site
        obtain ⟨t', evs', hx'⟩ := any _ _ _ _ _ _ _ _ _ hx m'.store
        exact ⟨there, hp, hmode, hf, t', evs', hx'⟩
      have count : (m'.counts f.origin).sites = (m.counts f.origin).sites := by
        rcases stepAt_launches step with ⟨_, same, _⟩ | ⟨st₂, f₂, _, _, _, eq, site₂, _, sites, _⟩
        · exact same _
        · rw [sites, ite_eq_right]
          intro one
          have same := (atSite_unique reach site site₂ one).1
          exact own (by rw [eq, same])
      rw [← count]
      exact ih reach' site'

/-! ## The frame a recorded point is of -/

/-- Each recorded launch was taken by a frame that stood at the site, on the
way to the machine. -/
theorem launch_origin {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ x ∈ m.launches, ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ Reaches c env m₁ m ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point) := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => ∀ x ∈ m.launches, ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ Reaches c env m₁ m ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point))
    (fun x hx => absurd hx List.not_mem_nil) ?_ reach
  intro m m' src here old step x hx
  have before : x ∈ m.launches → ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ Reaches c env m₁ m' ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point) := fun hx => by
    obtain ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest, eq⟩ := old x hx
    exact ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest.tail step, eq⟩
  rcases stepAt_launches step with ⟨same, _⟩ | ⟨st, f, members, cells, next, rfl, site, new⟩
  · rw [same] at hx
    exact before hx
  · rw [new.launches] at hx
    rcases List.mem_cons.mp hx with eq | hx
    · exact ⟨m, st, f, members, cells, next, m', here, site, step, .refl _, eq⟩
    · exact before hx

/-- The point a machine shows for a site is of a frame that stood at it, at
that machine or on the way to it. -/
theorem sitePoint_site {m : Machine P} (reach : Reaches c env (Machine.start c) m) {o : StrandId} {n : Nat}
    {pt : P} (h : m.sitePoint? c o n = some pt) :
    ∃ m₀ st f members cells next, Reaches c env (Machine.start c) m₀ ∧ Reaches c env m₀ m ∧
      AtSite c m₀ st f members cells next ∧ f.origin = o ∧ (m₀.counts f.origin).sites = n ∧ f.point = pt := by
  unfold Machine.sitePoint? at h
  split at h
  · rename_i x hx
    cases h
    have key : x.1 = (o, n) := by simpa using List.find?_some hx
    obtain ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest, eq⟩ :=
      launch_origin reach x (List.mem_of_find?_eq_some hx)
    rw [eq] at key ⊢
    cases key
    exact ⟨m₀, st, f, members, cells, next, start, .step _ _ _ _ first rest, site, rfl, rfl, rfl⟩
  · split at h
    · rename_i count
      obtain ⟨st, hst, here⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨f, members, cells, next, site, origin, point⟩ :=
        atSite_of_strandPoint (strand?_of_nodup (strandIds_nodup reach) hst) here
      exact ⟨m, st, f, members, cells, next, reach, .refl _, site, origin, by rw [origin]; exact count, point⟩
    · cases h

/-- A launching machine shows the point its site has. -/
theorem launched_point {m : Machine P} {o : StrandId} {n : Nat} {m₀ : Machine P} {f : Frame P}
    (h : Launched c env m o n m₀ f) : m.sitePoint? c o n = some f.point := by
  obtain ⟨start, _, rfl, rfl, st, members, cells, next, m₁, site, first, rest⟩ := h
  refine sitePoint_recorded (Lineage.append (start.tail first) rest) (launches_kept rest _ ?_)
  rw [(launch_recorded site first).launches]
  exact List.mem_cons_self

/-- Every launch recorded one step from a machine with no race has a launching
machine with no race. -/
theorem launched_exists {m m' : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (step : stepAt c env m src = some m') {o : StrandId} {n : Nat} {pt : P}
    (mem : ((o, n), pt) ∈ m'.launches) : ∃ y : Machine P × Frame P, Launched c env m' o n y.1 y.2 := by
  have before : ((o, n), pt) ∈ m.launches → ∃ y : Machine P × Frame P, Launched c env m' o n y.1 y.2 := by
    intro mem
    obtain ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest, eq⟩ := launch_origin reach _ mem
    cases eq
    exact ⟨(m₀, f), start,
      fun race => free (race_of_prefix race (prefix_of_reaches start (.step _ _ _ _ first rest))), rfl, rfl,
      st, members, cells, next, m₁, site, first, rest.tail step⟩
  rcases stepAt_launches step with ⟨same, _⟩ | ⟨st, f, members, cells, next, rfl, site, new⟩
  · rw [same] at mem
    exact before mem
  · rw [new.launches] at mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨(m, f), reach, free, rfl, rfl, st, members, cells, next, m', site, step, .refl _⟩
    · exact before mem

/-! ## The views at a machine -/

/-- A site has the view of the place its frame stands at, at every machine
from there on. -/
theorem viewsAt_atSite (any : SitesAnyStore (P := P) c) (views : P → SiteView Q) {m n : Machine P}
    (start : Reaches c env (Machine.start c) m) (path : Reaches c env m n) {st : Strand P} {f : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st f members cells next) :
    viewsAt c views n f.origin (m.counts f.origin).sites = views f.point := by
  unfold viewsAt
  rw [sitePoint_atSite any path start site]

/-- The site of a member keeps its view at every later machine. -/
theorem viewsAt_member (views : P → SiteView Q) {m n : Machine P} (start : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) {x : StrandId × MemberKey} (mem : x ∈ m.members) :
    viewsAt c views n x.2.origin x.2.site = viewsAt c views m x.2.origin x.2.site := by
  obtain ⟨pt, here⟩ := members_recorded start x mem
  unfold viewsAt
  rw [sitePoint_recorded start here, sitePoint_recorded (Lineage.append start path) (launches_kept path _ here)]

/-- A choice permitted at each launch is permitted at the views of every
machine an execution reaches. -/
theorem permittedChoice_viewsAt {J : Judges Q} {views : P → SiteView Q}
    (choice : PermittedLaunches c env J views (Machine.start c)) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : PermittedChoice J (viewsAt c views m) env := by
  intro o n taken
  unfold viewsAt
  split
  · rename_i pt shown
    obtain ⟨m₀, st, f, members, cells, next, start, _, site, origin, count, point⟩ := sitePoint_site reach shown
    rw [← point]
    exact choice m₀ st f members cells next start site (by rw [count, origin]; exact taken)
  · simp [SiteView.permits, Judges.runPermits]

end LaunchViews
end Kernel
