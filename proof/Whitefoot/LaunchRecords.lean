module

public import Whitefoot.LaunchViews
public import Whitefoot.SafetyMachine
public import Whitefoot.OwnProofs.Common
public import Whitefoot.RaceByEvents
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! # Launch records across guard retries -/

@[expose] public section

namespace Kernel
namespace LaunchViews

open EndOf

variable {C P : Type} [Code C P] {c : C} {env : Env}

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
    (counts : ∀ y, (k.counts y).sites = (m.counts y).sites) (members : k.members = m.members) : Records f m n where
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
            (fun y => (Machine.sites_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _)) y).trans rfl)
            ((Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl)
    all_goals
      rename_i hmode'
      have hmode' := hmode.symm.trans hmode'
      cases hmode'

/-- The step that frees an ordinal. The machine after cleaning the
result has the original tables, even if its store and trace differ. -/
def Retirement (src : StepSource) (m n : Machine P) : Prop :=
  ∃ st : Strand P, src = .strand st.id ∧ m.strand? st.id = some st ∧ RetiredSites st m n

/-- A step keeps the record of launches, each origin's count of sites and the
sites' members, launches a site or retires a guard attempt. -/
theorem stepAt_launches {m m' : Machine P} {src : StepSource} (h : stepAt c env m src = some m') :
    (m'.launches = m.launches ∧ (∀ y, (m'.counts y).sites = (m.counts y).sites) ∧ m'.members = m.members) ∨
    (∃ st f members cells next, src = .strand st.id ∧ AtSite c m st f members cells next ∧ Records f m m') ∨
    Retirement src m m' := by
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
    have commitEq := committed hs h
    have same := congrArg Prod.snd commitEq
    obtain ⟨live, ⟨st, hst, active⟩, room⟩ := stepStrand_next_shape hs
    have id : st.id = s := by
      have := List.find?_some hst
      simpa using this
    subst id
    by_cases site : ∃ f members cells next, AtSite c m st f members cells next
    · obtain ⟨f, members, cells, next, site⟩ := site
      exact .inr (.inl ⟨st, f, members, cells, next, rfl, site, launch_recorded site step⟩)
    have unchanged : n.kept.2 = m.kept.2 →
        m'.launches = m.launches ∧ (∀ y, (m'.counts y).sites = (m.counts y).sites) ∧ m'.members = m.members :=
      fun eq => same_of_kept (same.trans eq)
    simp only [stepStrand, live, hst, active, room, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · exact .inl (unchanged (congrArg Prod.snd (pendingStep_kept hs)))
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
            rcases applyControl_sites hs none with eq | ⟨g, u, attempt, cut, ready, retired⟩
            · exact .inl (unchanged (eq.trans
                ((congrArg Prod.snd ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl)))
            · exact .inr (.inr ⟨st, rfl, hst, g, u, attempt,
                cut.trans (((noteClaims_kept _ _).trans (emit_kept _ _ _)).trans rfl),
                ready, commitEq.trans retired⟩)
      · split at hs
        · cases hs
        · split at hs
          · rename_i n₁ h₁
            split at hs
            · rename_i n₂ h₂
              cases hs
              refine .inl (unchanged (congrArg Prod.snd ?_))
              rw [setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept h₂, reduceCells_kept h₁,
                emit_kept]
            · cases hs
          · cases hs
      · split at hs
        · cases hs
        · split at hs
          · rename_i n₁ h₁
            cases hs
            refine .inl (unchanged (congrArg Prod.snd ?_))
            rw [setStrand_kept, lifecycleWrite_kept h₁, emit_kept]
          · cases hs
      · exact .inl (unchanged (congrArg Prod.snd (atomicStep_kept hs)))

/-! ## The record at a machine an execution reaches -/

/-- At a reached machine each recorded launch is of a site its origin has
counted, and no two are of one site. -/
theorem launches_fresh {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    (∀ x ∈ m.launches, x.1.2 < (m.counts x.1.1).sites) ∧ (m.launches.map (·.1)).Nodup := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => (∀ x ∈ m.launches, x.1.2 < (m.counts x.1.1).sites) ∧ (m.launches.map (·.1)).Nodup)
    ⟨fun x hx => absurd hx List.not_mem_nil, List.nodup_nil⟩ ?_ reach
  intro m m' src _ ⟨below, apart⟩ step
  rcases stepAt_launches step with ⟨same, sites, _⟩ | ⟨st, f, _, _, _, _, _, new, sites, _⟩ | gone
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

  · obtain ⟨_, _, _, g, u, _, cut, _, retired⟩ := gone
    rw [Machine.launches_of_kept retired]
    change (∀ x ∈ u.launches.filter (fun x =>
        !(g.child x.1.1 || (x.1.1 == g.origin && decide (g.base.sites ≤ x.1.2)))),
        x.1.2 < (m'.counts x.1.1).sites) ∧ _
    constructor
    · intro x hx
      obtain ⟨mem, survives⟩ := List.mem_filter.mp hx
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at survives
      rw [Machine.sites_of_kept retired, StepWalk.counts_retire, survives.1,
        ite_eq_right (by decide : ¬ false = true)]
      split
      · rename_i eq
        have bound := survives.2
        simpa [eq] using bound
      · rw [Machine.sites_of_kept cut]
        rw [Machine.launches_of_kept cut] at mem
        exact below x mem
    · rw [← Machine.launches_of_kept cut] at apart
      exact List.Pairwise.sublist (List.filter_sublist.map _) apart

/-- A historical launch either survives or has a first step which
removes it. Looking only at the final table would miss reuse. -/
theorem launch_interval {m n : Machine P}
    {x : (StrandId × Nat) × P} (mem : x ∈ m.launches) :
    (∀ u, Reaches c env m u → Reaches c env u n → x ∈ u.launches) ∨
    ∃ a b src, Reaches c env m a ∧ stepAt c env a src = some b ∧ Reaches c env b n ∧
      Retirement src a b ∧ x ∈ a.launches ∧ x ∉ b.launches := by
  classical
  by_cases all : ∀ u, Reaches c env m u → Reaches c env u n → x ∈ u.launches
  · exact .inl all
  right
  simp only [Classical.not_forall] at all
  obtain ⟨u, pre, post, lost⟩ := all
  revert mem post lost
  induction pre with
  | refl => exact fun mem _ lost => absurd mem lost
  | step a b u src step rest ih =>
    intro mem post lost
    by_cases keep : x ∈ b.launches
    · obtain ⟨v, w, r, before, move, after, gone⟩ := ih keep post lost
      exact ⟨v, w, r, .step _ _ _ _ step before, move, after, gone⟩
    · refine ⟨a, b, src, .refl _, step, ?_, ?_, mem, keep⟩
      · exact rest.trans post
      rcases stepAt_launches step with ⟨same, _⟩ | ⟨_, _, _, _, _, _, _, new⟩ | gone
      · rw [same] at keep
        exact absurd mem keep
      · exfalso
        apply keep
        rw [new.launches]
        exact List.mem_cons_of_mem _ mem
      · exact gone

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

/-- On an interval without retirement, all historical launches remain
available. In particular an execution without attempts has this property. -/
theorem launches_kept {m n : Machine P} (path : Reaches c env m n)
    (stable : ∀ a b src, Reaches c env m a → stepAt c env a src = some b →
      Reaches c env b n → ¬ Retirement src a b) : ∀ x ∈ m.launches, x ∈ n.launches := by
  intro x mem
  rcases launch_interval (c := c) (env := env) (n := n) mem with all | ⟨a, b, src, pre, step, post, gone, _⟩
  · exact all n path (.refl _)
  · exact absurd gone (stable a b src pre step post)

theorem Retirement.previous {src : StepSource} {m n : Machine P} (gone : Retirement src m n)
    {x : (StrandId × Nat) × P} (mem : x ∈ n.launches) : x ∈ m.launches := by
  obtain ⟨_, _, _, _, _, _, cut, _, retired⟩ := gone
  rw [Machine.launches_of_kept retired] at mem
  rw [← Machine.launches_of_kept cut]
  exact (List.mem_filter.mp mem).1

theorem Retirement.member {src : StepSource} {m n : Machine P} (gone : Retirement src m n)
    {x : StrandId × MemberKey} (mem : x ∈ n.members) : x ∈ m.members := by
  obtain ⟨_, _, _, _, _, _, cut, _, retired⟩ := gone
  rw [Machine.members_of_kept retired] at mem
  rw [← Machine.members_of_kept cut]
  exact (List.mem_filter.mp mem).1

/-- An ordinal below the new count cannot have been freed at this
step. This includes retries by other origins. -/
theorem launch_below {m n : Machine P} {src : StepSource} {o : StrandId} {i : Nat} {pt : P}
    (step : stepAt c env m src = some n) (mem : ((o, i), pt) ∈ m.launches)
    (low : i < (n.counts o).sites) : ((o, i), pt) ∈ n.launches := by
  rcases stepAt_launches step with ⟨same, _⟩ | ⟨_, _, _, _, _, _, _, new⟩ | gone
  · rw [same]
    exact mem
  · rw [new.launches]
    exact List.mem_cons_of_mem _ mem
  obtain ⟨_, _, _, g, u, _, cut, _, retired⟩ := gone
  rw [Machine.sites_of_kept retired, StepWalk.counts_retire] at low
  rw [Machine.launches_of_kept retired]
  change ((o, i), pt) ∈ u.launches.filter (fun x =>
    !(g.child x.1.1 || (x.1.1 == g.origin && decide (g.base.sites ≤ x.1.2))))
  refine List.mem_filter.mpr ⟨by rw [Machine.launches_of_kept cut]; exact mem, ?_⟩
  cases child : g.child o with
  | true =>
    rw [child, ite_eq_left rfl] at low
    exact False.elim (Nat.not_lt_zero _ low)
  | false =>
    by_cases same : o = g.origin
    · subst o
      have bound : i < g.base.sites := by simpa [child] using low
      simp [child, bound]
    · simp [child, same]

/-- Each recorded launch was taken by a frame that stood at the site, on the
way to the machine. -/
theorem launch_origin {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ x ∈ m.launches, ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ LaunchSpan c env x m₁ m ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point) := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => ∀ x ∈ m.launches, ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ LaunchSpan c env x m₁ m ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point))
    (fun x hx => absurd hx List.not_mem_nil) ?_ reach
  intro m m' src here old step x hx
  have before : x ∈ m.launches → ∃ m₀ st f members cells next m₁, Reaches c env (Machine.start c) m₀ ∧
      AtSite c m₀ st f members cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧ LaunchSpan c env x m₁ m' ∧
      x = ((f.origin, (m₀.counts f.origin).sites), f.point) := fun prior => by
    obtain ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest, eq⟩ := old x prior
    exact ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest.next step hx, eq⟩
  rcases stepAt_launches step with ⟨same, _⟩ | ⟨st, f, members, cells, next, rfl, site, new⟩ | gone
  · rw [same] at hx
    exact before hx
  · rw [new.launches] at hx
    rcases List.mem_cons.mp hx with eq | hx
    · exact ⟨m, st, f, members, cells, next, m', here, site, step, .here (by rw [new.launches, eq]; exact List.mem_cons_self), eq⟩
    · exact before hx
  · exact before (gone.previous hx)

/-- A launching machine shows the point its site has. -/
theorem launched_point {m : Machine P} {o : StrandId} {n : Nat} {m₀ : Machine P} {f : Frame P}
    (h : Launched c env m o n m₀ f) : m.sitePoint? c o n = some f.point := by
  obtain ⟨_, _, _, _, _, _, step, span⟩ := h.installed
  exact sitePoint_recorded ((h.reached.tail step).trans span.reaches) span.recorded

/-- Every launch recorded one step from a machine with no race has a launching
machine with no race. -/
theorem launched_exists {m m' : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (step : stepAt c env m src = some m') {o : StrandId} {n : Nat} {pt : P}
    (mem : ((o, n), pt) ∈ m'.launches) : ∃ y : Machine P × Frame P, Launched c env m' o n y.1 y.2 := by
  have before : ((o, n), pt) ∈ m.launches → ∃ y : Machine P × Frame P, Launched c env m' o n y.1 y.2 := by
    intro prior
    obtain ⟨m₀, st, f, members, cells, next, m₁, start, site, first, rest, eq⟩ := launch_origin reach _ prior
    cases eq
    exact ⟨(m₀, f), start,
      fun race => free (race_of_prefix race (prefix_of_reaches start (.step _ _ _ _ first rest.reaches))), rfl, rfl,
      st, members, cells, next, m₁, site, first, rest.next step mem⟩
  rcases stepAt_launches step with ⟨same, _⟩ | ⟨st, f, members, cells, next, rfl, site, new⟩ | gone
  · rw [same] at mem
    exact before mem
  · rw [new.launches] at mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨(m, f), reach, free, rfl, rfl, st, members, cells, next, m', site, step, .here (by rw [new.launches]; exact List.mem_cons_self)⟩
    · exact before mem
  · exact before (gone.previous mem)

/-- Within an installation a later launch cannot introduce another
member at the same ordinal. Retirement can only delete members. -/
theorem member_at_installation {a b : Machine P} {k : MemberKey} {y : StrandId} {pt : P}
    (reach : Reaches c env (Machine.start c) a)
    (span : LaunchSpan c env ((k.origin, k.site), pt) a b)
    (mem : (y, k) ∈ b.members) : (y, k) ∈ a.members := by
  induction span with
  | here => exact mem
  | @next u v src path step _ ih =>
    apply ih
    rcases stepAt_launches step with ⟨_, _, same⟩ | ⟨_, f, _, _, _, _, _, new⟩ | gone
    · rw [← same]
      exact mem
    · rcases new.members _ mem with prev | ⟨origin, site⟩
      · exact prev
      have low : k.site < (u.counts k.origin).sites :=
        (launches_fresh (reach.trans path.reaches)).1 _ path.recorded
      change k.origin = f.origin at origin
      change k.site = (u.counts f.origin).sites at site
      rw [site, origin] at low
      exact absurd low (Nat.lt_irrefl _)
    · exact gone.member mem

end LaunchViews
end Kernel
