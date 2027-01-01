module

public import Whitefoot.LaunchViews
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
has one point (`launches_fresh`), later machines keep it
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

/-! ## What a step records -/

private theorem same_of_kept {m n : Machine P} (h : n.kept.2 = m.kept.2) :
    n.launches = m.launches ∧ (∀ y, (n.counts y).sites = (m.counts y).sites) ∧ n.members = m.members :=
  ⟨congrArg Prod.fst h, fun y => congrFun (congrArg (·.2.2) h) y, congrArg (·.2.1) h⟩

private theorem committed {m m' n : Machine P} {s : StrandId} {e : List Effect}
    (hs : stepStrand c env m s = .next n e) (h : stepBy c env m s = some m') : m'.kept = n.kept := by
  simp only [stepBy, hs] at h
  split at h
  · cases h
    rfl
  · cases h

/-- What the launch of a site by frame `f` makes of a machine's record. -/
structure Records (f : Frame P) (m n : Machine P) : Prop where
  launches : n.launches = ((f.origin, (m.counts f.origin).sites), f.point) :: m.launches
  sites : ∀ y, (n.counts y).sites = if y = f.origin then (m.counts f.origin).sites + 1 else (m.counts y).sites
  members : ∀ x ∈ n.members, x ∈ m.members ∨ (x.2.origin = f.origin ∧ x.2.site = (m.counts f.origin).sites)

theorem Records.from {f : Frame P} {m k n : Machine P} (h : Records f k n) (launches : k.launches = m.launches)
    (counts : ∀ y, k.counts y = m.counts y) (members : k.members = m.members) : Records f m n where
  launches := by rw [h.launches, launches, counts]
  sites := fun y => by rw [h.sites y, counts f.origin, counts y]
  members := fun x hx => by
    have := h.members x hx
    rw [counts, members] at this
    exact this

/-- The step of a strand that stands at a site records its launch, the frame's
point by its origin and the sites that origin reached before. -/
theorem launch_recorded {m m' : Machine P} {st : Strand P} {f : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st f members cells next) (h : stepAt c env m (.strand st.id) = some m') :
    Records f m m' := by
  have h : stepBy c env m st.id = some m' := h
  obtain ⟨n, e, hs⟩ := stepBy_next h
  have same := same_of_kept (congrArg Prod.snd (committed hs h))
  suffices goal : Records f m n from
    ⟨same.1.trans goal.launches, fun y => (same.2.1 y).trans (goal.sites y),
      fun x hx => goal.members x (same.2.2 ▸ hx)⟩
  obtain ⟨live, ⟨st', hst', active⟩, room⟩ := stepStrand_next_shape hs
  obtain ⟨hst, hp, hmode, ⟨callers, hf⟩, store, evs, hx⟩ := site
  cases hst.symm.trans hst'
  simp only [stepStrand, live, hst, active, room, Bool.false_eq_true, ↓reduceIte] at hs
  split at hs
  · rename_i hp'
    rw [hp] at hp'
    cases hp'
  · split at hs
    · simp only [rowStep] at hs
      split at hs
      · cases hs
      · rename_i f' callers' hf'
        have hf' : st.frames = f' :: callers' := hf'
        rw [hf] at hf'
        cases hf'
        split at hs
        · cases hs
        · rename_i store' evs' ctl hx'
          cases hx.symm.trans hx'
          obtain ⟨_, new, more, begun⟩ := overlap_kept hs
          exact Records.from ⟨new, more, begun⟩
            ((Machine.launches_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl)
            (fun y => by rw [← Machine.afterStampedRow_eq]; exact ReplaySteps.stamped_counts m st.id store evs _ y)
            ((Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl)
    all_goals
      rename_i hmode'
      have hmode' := hmode.symm.trans hmode'
      cases hmode'

/-- A step keeps the record of launches, each origin's count of sites and the
sites' members, or launches the overlap site its strand stands at. -/
theorem stepAt_launches {m m' : Machine P} {src : StepSource} (h : stepAt c env m src = some m') :
    (m'.launches = m.launches ∧ (∀ y, (m'.counts y).sites = (m.counts y).sites) ∧ m'.members = m.members) ∨
    ∃ st f members cells next, src = .strand st.id ∧ AtSite c m st f members cells next ∧ Records f m m' := by
  cases src with
  | terminate =>
    left
    simp only [stepAt] at h
    split at h
    · simp only [terminateStep] at h
      split at h
      · split at h
        · cases h
          exact ⟨rfl, fun _ => rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  | host s =>
    left
    simp only [stepAt] at h
    split at h
    · exact same_of_kept (congrArg Prod.snd (produce_kept h))
    · cases h
  | strand s =>
    have step := h
    have h : stepBy c env m s = some m' := h
    obtain ⟨n, e, hs⟩ := stepBy_next h
    have same := congrArg Prod.snd (committed hs h)
    obtain ⟨live, ⟨st, hst, active⟩, room⟩ := stepStrand_next_shape hs
    have id : st.id = s := by
      have := List.find?_some hst
      simpa using this
    subst id
    by_cases site : ∃ f members cells next, AtSite c m st f members cells next
    · obtain ⟨f, members, cells, next, site⟩ := site
      exact .inr ⟨st, f, members, cells, next, rfl, site, launch_recorded site step⟩
    refine .inl (same_of_kept (same.trans ?_))
    simp only [stepStrand, live, hst, active, room, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · exact congrArg Prod.snd (pendingStep_kept hs)
    · rename_i hp
      split at hs
      · rename_i hmode
        simp only [rowStep] at hs
        split at hs
        · cases hs
        · rename_i f callers hf
          split at hs
          · cases hs
          · rename_i store evs ctl hx
            have none : ¬∃ members cells next, ctl = .overlap members cells next := by
              rintro ⟨members, cells, next, rfl⟩
              exact site ⟨f, members, cells, next, hst, hp, hmode, ⟨callers, hf⟩, store, evs, hx⟩
            exact (applyControl_sites hs none).trans
              ((congrArg Prod.snd ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl)
      · split at hs
        · cases hs
        · split at hs
          · rename_i n₁ h₁
            split at hs
            · rename_i n₂ h₂
              cases hs
              refine congrArg Prod.snd ?_
              rw [setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept h₂, reduceCells_kept h₁,
                emit_kept]
            · cases hs
          · cases hs
      · split at hs
        · cases hs
        · split at hs
          · rename_i n₁ h₁
            cases hs
            refine congrArg Prod.snd ?_
            rw [setStrand_kept, lifecycleWrite_kept h₁, emit_kept]
          · cases hs
      · exact congrArg Prod.snd (atomicStep_kept hs)

/-! ## The record at a machine an execution reaches -/

/-- At a reached machine each recorded launch is of a site its origin has
counted, and no two are of one site. -/
theorem launches_fresh {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    (∀ x ∈ m.launches, x.1.2 < (m.counts x.1.1).sites) ∧ (m.launches.map (·.1)).Nodup := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => (∀ x ∈ m.launches, x.1.2 < (m.counts x.1.1).sites) ∧ (m.launches.map (·.1)).Nodup)
    ⟨fun x hx => absurd hx List.not_mem_nil, List.nodup_nil⟩ ?_ reach
  intro m m' src _ ⟨below, apart⟩ step
  rcases stepAt_launches step with ⟨same, sites, _⟩ | ⟨st, f, _, _, _, _, _, new, sites, _⟩
  · rw [same]
    exact ⟨fun x hx => by rw [sites]; exact below x hx, apart⟩
  · rw [new]
    constructor
    · intro x hx
      rw [sites]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ite_eq_left rfl]
        exact Nat.lt_succ_self _
      · have old := below x hx
        split
        · rename_i eq
          rw [eq] at old
          exact Nat.lt_succ_of_lt old
        · exact old
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, apart⟩
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
      have old := below x hx
      have eq : x.1 = (f.origin, (m.counts f.origin).sites) := eq
      rw [eq] at old
      exact Nat.lt_irrefl _ old

/-- Later machines keep each recorded launch. -/
theorem launches_kept {m n : Machine P} (path : Reaches c env m n) : ∀ x ∈ m.launches, x ∈ n.launches := by
  induction path with
  | refl => exact fun _ hx => hx
  | step m m' n src step _ ih =>
    intro x hx
    apply ih
    rcases stepAt_launches step with ⟨same, _⟩ | ⟨_, _, _, _, _, _, _, new⟩
    · rw [same]
      exact hx
    · rw [new.launches]
      exact List.mem_cons_of_mem _ hx

private theorem find?_of_keys {K V : Type} [BEq K] [LawfulBEq K] {k : K} {v : V} :
    ∀ {l : List (K × V)}, (l.map (·.1)).Nodup → (k, v) ∈ l → l.find? (·.1 == k) = some (k, v)
  | [], _, mem => absurd mem List.not_mem_nil
  | x :: l, apart, mem => by
    rw [List.map_cons, List.nodup_cons] at apart
    rcases List.mem_cons.mp mem with eq | mem
    · rw [← eq]
      exact List.find?_cons_of_pos (by simp)
    · have ne : x.1 ≠ k := fun eq => apart.1 (eq ▸ List.mem_map_of_mem (f := (·.1)) mem)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact find?_of_keys apart.2 mem

/-- A recorded site has its recorded point. -/
theorem sitePoint_recorded {m : Machine P} (reach : Reaches c env (Machine.start c) m) {o : StrandId} {n : Nat}
    {pt : P} (mem : ((o, n), pt) ∈ m.launches) : m.sitePoint? c o n = some pt := by
  unfold Machine.sitePoint?
  rw [find?_of_keys (launches_fresh reach).2 mem]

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
