module

public import Whitefoot.LaunchViewsProof
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.CallProof.Standing

/-!
# The step that began the members of a taken run [WAIT-2, PAR-1]

Each member an execution lists with its run's permission taken was begun by
one step of a frame that stood at the run's site (`member_launched`), as the
first activation of a strand of its own. Two members of one run were begun by
the same step (`launched_together`), and the views of a later machine still
give the run the view of the point that frame stood at (`launch_view`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open EndOf ReadyArrivalsProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}

/-- The launch, by the step of frame `g` at turn `j`, of the run of which
strand `y` is the member with key `key`. -/
structure MemberLaunch (c : C) (env : Env) (ms : Nat → Machine P) (n j : Nat) (st : Strand P) (g : Frame P)
    (members : List (P × List (String × Held))) (cells : List Cell) (next : P) (y : StrandId) (key : MemberKey) :
    Prop where
  begins : MemberBegins c env ms n j st.id st g y key
  site : AtSite c (ms j) st g members cells next
  choice : env.overlap g.origin ((ms j).counts g.origin).sites = true
  origin : key.origin = g.origin
  count : key.site = ((ms j).counts g.origin).sites
  child : Lineage.Present (ms (j + 1)) y
  index : key.index < members.length
  id : y = g.origin ++ [((ms j).counts g.origin).started + key.index]

theorem MemberLaunch.within {n' j : Nat} {st : Strand P} {g : Frame P} {members : List (P × List (String × Held))}
    {cells : List Cell} {next : P} {y : StrandId} {key : MemberKey}
    (h : MemberLaunch c env ms n j st g members cells next y key) (lt : j < n') :
    MemberLaunch c env ms n' j st g members cells next y key :=
  { h with begins := { h.begins with lt := lt } }

omit [Code C P] in
theorem prepared_members (m : Machine P) (s o : StrandId) (store : Store) (evs : List RowEvent) :
    (Launch.prepare m s o store evs).members = m.members := by
  show (m.afterRow s store evs).members = m.members
  exact (Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans rfl

/-- A member that the step of a launch adds is one of those the launch lists,
numbered below the frame that launched it. -/
theorem members_after_launch {m m' : Machine P} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c m st g members cells next) (step : stepBy c env m st.id = some m')
    {y : StrandId} {key : MemberKey} (mem : (y, key) ∈ m'.members) :
    (y, key) ∈ m.members ∨ ∃ i, i < members.length ∧ y = g.origin ++ [(m.counts g.origin).started + i] ∧
      key = ⟨g.origin, (m.counts g.origin).sites, i, env.overlap g.origin (m.counts g.origin).sites⟩ := by
  obtain ⟨here, pend, mode, ⟨callers, frames⟩, store, evs, row⟩ := site
  obtain ⟨_, _, hs⟩ := stepBy_next step
  obtain ⟨live, ⟨st', here', active⟩, room⟩ := stepStrand_next_shape hs
  obtain rfl := Option.some.inj (here.symm.trans here')
  have R : Launch.Running c env m st g callers store evs (.overlap members cells next) :=
    ⟨live, here, active, room, pend, mode, frames, row⟩
  have starts : ((Launch.prepare m st.id g.origin store evs).counts g.origin).started =
      (m.counts g.origin).started := by
    rw [Launch.preparedCount]
  -- A new member is one of those the launch lists.
  have listed : ∀ taken', (y, key) ∈ Launch.records g.origin (m.counts g.origin).sites taken'
      (m.counts g.origin).started 0 members.length →
      ∃ i, i < members.length ∧ y = g.origin ++ [(m.counts g.origin).started + i] ∧
        key = ⟨g.origin, (m.counts g.origin).sites, i, taken'⟩ := by
    intro taken' new
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp new
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    rw [Launch.recordSize] at lt
    rw [Launch.recordAt _ _ _ _ _ _ _ lt, Nat.zero_add] at hi
    obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj hi)
    exact ⟨i, lt, e.symm, e'.symm⟩
  by_cases choice : env.overlap g.origin (m.counts g.origin).sites = true
  · have left := Launch.takenExact R choice step
    obtain ⟨_, batch, _, all, _⟩ := left.batch
    rw [all, batch.members, prepared_members, starts] at mem
    rw [choice]
    exact (List.mem_append.mp mem).imp_right (listed true)
  · have ordered := Bool.eq_false_iff.mpr choice
    have left := Launch.orderedExact R ordered step
    obtain ⟨_, batch, _, all, _⟩ := left.batch
    rw [all, batch.members, prepared_members, starts] at mem
    rw [ordered]
    exact (List.mem_append.mp mem).imp_right (listed false)

/-- Each member of a taken run was begun by the step that launched the run. -/
theorem member_launched_of_choice (run : RunTo c env ms n) {y : StrandId} {key : MemberKey} (mem : (y, key) ∈ (ms n).members)
    (taken : key.taken = true ∨ env.overlap key.origin key.site = true) :
    ∃ j st g members cells next, MemberLaunch c env ms n j st g members cells next y key := by
  induction n with
  | zero =>
    rw [run.1] at mem
    exact absurd mem List.not_mem_nil
  | succ n ih =>
    have before : (y, key) ∈ (ms n).members →
        ∃ j st g members cells next, MemberLaunch c env ms (n + 1) j st g members cells next y key := fun old =>
      let ⟨j, st, g, members, cells, next, h⟩ := ih (run.before (Nat.le_succ n)) old
      ⟨j, st, g, members, cells, next, h.within (Nat.lt_succ_of_lt h.begins.lt)⟩
    obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self n)
    rcases LaunchViews.stepAt_launches step with ⟨_, _, same⟩ | ⟨st, g, members, cells, next, rfl, site, _⟩
    · rw [same] at mem
      exact before mem
    have reach := run.started (Nat.le_succ n)
    have step' : stepBy c env (ms n) st.id = some (ms (n + 1)) := step
    obtain ⟨here, pend, mode, ⟨callers, frames⟩, store, evs, row⟩ := id site
    obtain ⟨_, _, hs⟩ := stepBy_next step'
    obtain ⟨live, ⟨st', here', active⟩, room⟩ := stepStrand_next_shape hs
    obtain rfl := Option.some.inj (here.symm.trans here')
    have R : Launch.Running c env (ms n) st g callers store evs (.overlap members cells next) :=
      ⟨live, here, active, room, pend, mode, frames, row⟩
    rcases members_after_launch site step' mem with old | ⟨i, lt, id_, key_⟩
    · exact before old
    have choice : env.overlap g.origin ((ms n).counts g.origin).sites = true := by
      rw [key_] at taken
      exact taken.elim id id
    have left := Launch.takenExact R choice step'
    have ok := Launch.reachedValid reach
    have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some here)).1
      (List.getElem?_eq_getElem lt)
    refine ⟨n, st, g, members, cells, next, ⟨Nat.lt_succ_self n, ⟨?_, step', ?_, ?_⟩, mem, by rw [key_]; exact choice⟩, site, choice,
      by rw [key_], by rw [key_], by rw [id_]; exact ⟨_, child⟩, by rw [key_]; exact lt, by rw [key_]; exact id_⟩
    · exact ⟨reach, live, here, pend, mode, callers, frames⟩
    · intro z hz h hh e
      have al := frame_allocated reach hz (mem_framed.mpr ⟨h, hh, e⟩)
      have used := al.2 g.origin (((ms n).counts g.origin).started + i) (by rw [id_]; exact List.prefix_refl _)
      omega
    · refine ⟨_, List.mem_of_find?_eq_some child, _, List.mem_singleton.mpr rfl, ?_⟩
      rw [id_]
      rfl

/-- Each member of a taken run was begun by the step that launched the run. -/
theorem member_launched (run : RunTo c env ms n) {y : StrandId} {key : MemberKey} (mem : (y, key) ∈ (ms n).members)
    (taken : key.taken = true) :
    ∃ j st g members cells next, MemberLaunch c env ms n j st g members cells next y key :=
  member_launched_of_choice run mem (.inl taken)

/-- The number of sites an origin has reached does not fall. -/
theorem sites_rise {m m' : Machine P} (path : Reaches c env m m') (o : StrandId) :
    (m.counts o).sites ≤ (m'.counts o).sites := by
  induction path with
  | refl => exact Nat.le_refl _
  | step m m₁ m' src step _ ih =>
    refine Nat.le_trans ?_ ih
    rcases LaunchViews.stepAt_launches step with ⟨_, same, _⟩ | ⟨_, f, _, _, _, _, _, new⟩
    · exact Nat.le_of_eq (same o).symm
    · rw [new.sites]
      split
      · rename_i e
        rw [e]
        exact Nat.le_succ _
      · exact Nat.le_refl _

/-- Two members of one run were begun by one step of one frame. -/
theorem launched_together (run : RunTo c env ms n) {j j' : Nat} {st st' : Strand P} {g g' : Frame P}
    {members members' : List (P × List (String × Held))} {cells cells' : List Cell} {next next' : P}
    {y z : StrandId} {key key' : MemberKey} (h : MemberLaunch c env ms n j st g members cells next y key)
    (h' : MemberLaunch c env ms n j' st' g' members' cells' next' z key') (origin : key.origin = key'.origin)
    (site : key.site = key'.site) : j = j' ∧ st = st' ∧ g = g' := by
  have one : g.origin = g'.origin := h.origin.symm.trans (origin.trans h'.origin)
  have later : ∀ {i i' : Nat} {st st' : Strand P} {g g' : Frame P} {members members' : List (P × List (String × Held))}
      {cells cells' : List Cell} {next next' : P} {y z : StrandId} {key key' : MemberKey},
      MemberLaunch c env ms n i st g members cells next y key →
      MemberLaunch c env ms n i' st' g' members' cells' next' z key' → g.origin = g'.origin → key.site = key'.site →
      ¬ i < i' := by
    intro i i' st st' g g' members members' cells cells' next next' y z key key' h h' one site less
    have grown := (LaunchViews.launch_recorded h.site h.begins.begins.step).sites g.origin
    rw [ite_eq_left rfl] at grown
    have rise : ((ms (i + 1)).counts g.origin).sites ≤ ((ms i').counts g.origin).sites :=
      sites_rise (run.reaches less (Nat.le_of_lt h'.begins.lt)) g.origin
    have eq := h.count.symm.trans (site.trans h'.count)
    rw [← one] at eq
    omega
  obtain rfl : j = j' := by
    rcases Nat.lt_trichotomy j j' with less | eq | more
    · exact absurd less (later h h' one site)
    · exact eq
    · exact absurd more (later h' h one.symm site.symm)
  obtain ⟨rfl, rfl⟩ := LaunchViews.atSite_unique (run.started (Nat.le_of_lt h.begins.lt)) h.site h'.site one
  exact ⟨rfl, rfl, rfl⟩

/-- Recover both sides of a comparison with the same launch data,
before asking whether either has accessed its argument. -/
theorem common_launch (run : RunTo c env ms n) {v y : StrandId} {l k : MemberKey}
    (mv : (v, l) ∈ (ms n).members) (my : (y, k) ∈ (ms n).members)
    (tl : l.taken = true) (tk : k.taken = true) (origin : l.origin = k.origin) (site : l.site = k.site) :
    ∃ j st g members cells next, MemberLaunch c env ms n j st g members cells next v l ∧
      MemberLaunch c env ms n j st g members cells next y k := by
  obtain ⟨j, st, g, members, cells, next, L⟩ := member_launched run my tk
  obtain ⟨j', st', g', members', cells', next', R⟩ := member_launched run mv tl
  obtain ⟨sameTime, sameStrand, sameFrame⟩ := launched_together run R L origin site
  subst j' st' g'
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨_, _, _, _, _, _, row'⟩ := R.site
  rw [row] at row'
  cases row'
  exact ⟨_, _, _, _, _, _, R, L⟩

/-- The view a later machine gives a run is that of the point it was launched
from. -/
theorem launch_view (run : RunTo c env ms n) {views : P → SiteView Q} {j : Nat} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (site : AtSite c (ms j) st g members cells next)
    (step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1))) (lt : j < n) :
    viewsAt c views (ms n) g.origin ((ms j).counts g.origin).sites = views g.point := by
  have mem : ((g.origin, ((ms j).counts g.origin).sites), g.point) ∈ (ms n).launches := by
    refine LaunchViews.launches_kept (run.reaches lt (Nat.le_refl _)) _ ?_
    rw [(LaunchViews.launch_recorded site step).launches]
    exact List.mem_cons_self
  unfold viewsAt
  rw [LaunchViews.sitePoint_recorded (run.started (Nat.le_refl _)) mem]

/-- What the judgment of a permitted run of statements proves of a write of one
member and an access of another, each outside the storage its member creates:
their places are apart. -/
theorem run_separate {J : Judges Q} {xs : List (Member Q)} {i i' : Nat} {a b : FootAccess Q} {q q' : Q}
    (permits : (SiteView.run xs).permits J = true) (none_ : a.use.cell? = none)
    (hi : i < xs.length) (hi' : i' < xs.length) (ne : i ≠ i') (ha : a ∈ ((SiteView.run xs).member i).accesses)
    (hb : b ∈ ((SiteView.run xs).member i').accesses) (own : a.own = false) (own' : b.own = false)
    (write : a.use.writes = true) (place : a.place = some q) (place' : b.place = some q') :
    J.separate q q' = .proved := by
  simp only [SiteView.permits, Judges.runPermits, List.all_eq_true, List.mem_range] at permits
  have ok := permits i hi i' hi'
  simp [ne, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Judges.pairPermits] at ok
  simp [SiteView.member, List.getD, hi, hi'] at ha hb
  have pair := ok.2 a ha b hb
  have acc : accumulatingPair (J.accOf .statements xs) a.use b.use = false := by
    simp [accumulatingPair, none_]
  simpa [pairOk, own, own', write, acc, place, place'] using pair

end CallProof
end Kernel
