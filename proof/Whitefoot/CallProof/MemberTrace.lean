module

public import Whitefoot.CallProof.Launches
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.ContextParts
public import Whitefoot.ConcurrencyProof.RunningFrames

/-!
# Following the launch chosen for a trace access [PAR-1]

The last step of the original path can introduce a race. Its accesses all
belong to one strand. Keep that boundary in the trace when following the
path chosen by `denotesAt`, even if its last step is a different one.
-/

@[expose] public section


namespace Kernel.CallProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {p t n i : Nat} {m m' : Machine P} {e : Event} {a : Access}

/-- An event belongs to the step that added its index, including when
several events compare equal. -/
structure AtTurn (ms : Nat → Machine P) (t i : Nat) (e : Event) : Prop where
  fresh : (ms t).trace.size ≤ i
  seen : (ms (t + 1)).trace[i]? = some e

/-- Locate this occurrence on the supplied run, including when the
event was emitted by a launch before its child made any access. -/
theorem turn_of_event (run : RunTo c env ms p) (seen : (ms p).trace[i]? = some e)
    (later : (Machine.start c : Machine P).trace[i]? ≠ some e) : ∃ t < p, AtTurn ms t i e := by
  induction p with
  | zero =>
    rw [run.1] at seen
    exact (later seen).elim
  | succ p ih =>
    by_cases old : i < (ms p).trace.size
    · have pre := prefix_of_reaches (run.started (Nat.le_succ p)) (run.reaches (Nat.le_succ p) (Nat.le_refl _))
      obtain ⟨t, lt, at_⟩ := ih (run.before (Nat.le_succ p)) ((getElem?_of_prefix pre old).symm.trans seen)
      exact ⟨t, Nat.lt_succ_of_lt lt, at_⟩
    · exact ⟨p, Nat.lt_succ_self _, Nat.le_of_not_gt old, seen⟩

theorem turn_of_access (run : RunTo c env ms p) (seen : (ms p).trace[i]? = some e)
    (kind : e.kind = .access a) : ∃ t < p, AtTurn ms t i e :=
  turn_of_event run seen fun h =>
    Machine.start_event_access (List.mem_of_getElem? (Array.getElem?_toList.trans h)) a kind

omit [Code C P] in
theorem event_access (mem : e ∈ stepEvents m m') (kind : e.kind = .access a) :
    ∃ n : Nat, (stepAccesses m m')[n]? = some (e.strand, a) := by
  apply List.getElem?_of_mem
  exact List.mem_filterMap.mpr ⟨e, mem, by simp [kind]⟩

/-- Even after the last frame returns, the pending drop identifies the
activation whose releases the strand is carrying out. -/
theorem active_actor (reach : Reaches c env (Machine.start c) m) {s : StrandId} {st : Strand P}
    (look : m.strand? s = some st) (active : st.completed = false) : ∃ x, st.actor = some x := by
  unfold Strand.actor
  cases owes : st.pending.findSome? Pending.retires with
  | some x => exact ⟨x, rfl⟩
  | none =>
    cases stack : st.frames with
    | cons f fs => exact ⟨f.act, rfl⟩
    | nil =>
      rcases RunningFrames.framed reach s st look with done | frames | ⟨ps, x, pending⟩
      · exact absurd (active.symm.trans done) Bool.false_ne_true
      · exact absurd stack frames
      · rw [pending, List.findSome?_append] at owes
        cases h : ps.findSome? Pending.retires <;> rw [h] at owes <;> cases owes

/-- The trace index supplies the event origin and the acting strand, including
host production on behalf of that strand. -/
theorem AtTurn.made (at_ : AtTurn ms t i e) (run : RunTo c env ms p) (lt : t < p) (kind : e.kind = .access a) :
    ∃ n x st, MadeAt ms t n e.strand x a ∧ (ms t).strand? e.strand = some st ∧ st.origin = e.origin := by
  obtain ⟨n, listed⟩ := event_access (StrandTrace.mem_events at_.fresh at_.seen) kind
  obtain ⟨src, step⟩ := run.2 t lt
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨same, live, _⟩ := cause reach step listed
  obtain ⟨st, _, move⟩ := StrandTrace.moves reach step live
  have look : (ms t).strand? e.strand = some st := same ▸ move.before
  obtain ⟨x, actor⟩ := active_actor reach look (move.adds.active _ _ same.symm look)
  have origin := (move.origins i e at_.fresh at_.seen (fun _ h => by rw [kind] at h; cases h)).2
  exact ⟨n, x, st, ⟨listed, st, look, actor⟩, look, origin.symm⟩

theorem AtTurn.endpoint (at_ : AtTurn ms t i e) (run : RunTo c env ms p) (lt : t < p) :
    (ms p).trace[i]? = some e :=
  (getElem?_of_prefix (prefix_of_reaches (run.started lt) (run.reaches lt (Nat.le_refl _)))
    (StrandTrace.inside at_.seen)).trans at_.seen

/-- A taken member is an actual strand. A trace event with an origin
below it must have been made by a strand below it, after the launch. -/
theorem MemberLaunch.before_access (run : RunTo c env ms p) {j : Nat} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (at_ : AtTurn ms t i e) (kind : e.kind = .access a) (under : y <+: e.origin) :
    j < t ∧ y <+: e.strand := by
  have reach := run.started (Nat.le_refl _)
  have here := (StrandTrace.growth (run.started L.begins.lt) (run.reaches L.begins.lt (Nat.le_refl _))).present y L.child
  have owner := (StrandTrace.logged reach).homes i e (at_.endpoint run lt)
    (fun _ h => by rw [kind] at h; cases h)
  have pre := owner.longest y here under
  refine ⟨Nat.lt_of_not_ge ?_, pre⟩
  intro le
  obtain ⟨_, _, x, _, look, _⟩ := at_.made run lt kind
  have then_ := run.started (Nat.le_of_lt lt)
  have reserved := (FrameReach.struct_reaches then_).inv.ids x (List.mem_of_find?_eq_some look)
  rw [Lineage.foundId look] at reserved
  have used := (StrandTrace.growth then_ (run.reaches le (Nat.le_of_lt L.begins.lt))).reserved reserved
  rw [L.id] at pre
  have := used _ _ pre
  omega

/-- A cut in the trace inherited from the original path. -/
structure TraceCut (m : Machine P) (before : Array Event) (s : StrandId) : Prop where
  free : ¬ Race before
  initial : before.toList <+: m.trace.toList
  suffix : ∀ i e a, before.size ≤ i → m.trace[i]? = some e → e.kind = .access a → e.strand = s

theorem traceCut (reach : Reaches c env (Machine.start c) m) (free : ¬ Race m.trace)
    {src : StepSource} (step : stepAt c env m src = some m') : TraceCut m' m.trace src.concerns := by
  refine ⟨free, prefix_of_reaches reach (.step _ _ _ _ step (.refl _)), ?_⟩
  intro i e a fresh seen kind
  obtain ⟨_, listed⟩ := event_access (StrandTrace.mem_events fresh seen) kind
  exact (cause reach step listed).1.symm

omit [Code C P] in
theorem TraceCut.earlier {before : Array Event} {s : StrandId} (cut : TraceCut m before s)
    {j : Nat} {d : Event} {b : Access} (first : m.trace[i]? = some e) (last : m.trace[j]? = some d)
    (one : e.kind = .access a) (two : d.kind = .access b) (lt : i < j) (ne : e.strand ≠ d.strand) :
    before[i]? = some e := by
  have old : i < before.size := by
    apply Nat.lt_of_not_ge
    intro h
    exact ne ((cut.suffix i e a (by omega) first one).trans (cut.suffix j d b (by omega) last two).symm)
  exact (getElem?_of_prefix cut.initial old).symm.trans first

/-- Add one specified step without changing any earlier numbered machine. -/
theorem appendNumberedStep {u v : Machine P} {src : StepSource} (run : RunTo c env ms p)
    (last : ms p = u) (step : stepAt c env u src = some v) :
    ∃ ns, RunTo c env ns (p + 1) ∧ ns (p + 1) = v ∧ ∀ i ≤ p, ns i = ms i := by
  let next := fun i => if i ≤ p then ms i else v
  have keep : ∀ i ≤ p, next i = ms i := fun i h => ite_eq_left h
  have end_ : next (p + 1) = v := ite_eq_right (by omega)
  have ran : RunTo c env next (p + 1) := by
    refine ⟨(keep 0 (Nat.zero_le _)).trans run.1, ?_⟩
    intro i lt
    rw [keep i (by omega)]
    by_cases h : i = p
    · subst i
      rw [last, end_]
      exact ⟨src, step⟩
    · rw [keep (i + 1) (by omega)]
      exact run.2 i (by omega)
  exact ⟨next, ran, end_, keep⟩

/-- Extend a numbered execution while preserving every machine already numbered. -/
theorem extend_run (path : Reaches c env m m') (run : RunTo c env ms p) (last : ms p = m) :
    ∃ ns q, RunTo c env ns q ∧ p ≤ q ∧ ns q = m' ∧ ∀ i ≤ p, ns i = ms i := by
  induction path generalizing ms p with
  | refl => exact ⟨ms, p, run, Nat.le_refl _, last, fun _ _ => rfl⟩
  | step u v w src step _ ih =>
    obtain ⟨next, ran, end_, keep⟩ := appendNumberedStep run last step
    obtain ⟨ns, q, whole, le, done, same⟩ := ih ran end_
    exact ⟨ns, q, whole, by omega, done, fun i h => (same i (by omega)).trans (keep i h)⟩

/-- A selected launch gives one numbered path via the actual launching step. -/
theorem path_through {u v : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v m) :
    ∃ ms p j, RunTo c env ms p ∧ ms p = m ∧ j < p ∧ ms j = u ∧ ms (j + 1) = v := by
  have start : RunTo c env (fun _ => Machine.start c : Nat → Machine P) 0 :=
    ⟨rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  obtain ⟨xs, j, ran, _, end_, _⟩ := extend_run reach start rfl
  obtain ⟨ys, ran', after, keep⟩ := appendNumberedStep ran end_ step
  have now := (keep j (Nat.le_refl _)).trans end_
  obtain ⟨ms, p, run, le, done, same⟩ := extend_run rest ran' after
  exact ⟨ms, p, j, run, done, le, (same j (Nat.le_succ _)).trans now, (same _ (Nat.le_refl _)).trans after⟩

/-- The site counter identifies the step even on a path chosen afresh. -/
theorem launch_index (run : RunTo c env ms p) {j : Nat} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (lt : j < p) (site : AtSite c (ms j) st g members cells next)
    (step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)))
    {k : MemberKey} {y : StrandId} {st' : Strand P} {f : Frame P}
    {xs : List (P × List (String × Held))} {cs : List Cell} {q : P}
    (L : MemberLaunch c env ms p t st' f xs cs q y k)
    (origin : g.origin = k.origin) (count : ((ms j).counts k.origin).sites = k.site) :
    j = t ∧ g = f := by
  have one := origin.trans L.origin
  have eq := count.trans L.count
  rw [← origin, ← one] at eq
  have same : j = t := by
    have bound := L.begins.lt
    have later := (LaunchViews.launch_recorded site step).sites g.origin
    have later' := (LaunchViews.launch_recorded L.site L.begins.begins.step).sites f.origin
    rw [ite_eq_left rfl] at later later'
    rw [← one] at later'
    rcases Nat.lt_trichotomy j t with h | h | h
    · have : ((ms (j + 1)).counts g.origin).sites ≤ ((ms t).counts g.origin).sites :=
        sites_rise (run.reaches h (Nat.le_of_lt bound)) g.origin
      omega
    · exact h
    · have : ((ms (t + 1)).counts g.origin).sites ≤ ((ms j).counts g.origin).sites :=
        sites_rise (run.reaches h (Nat.le_of_lt lt)) g.origin
      omega
  subst t
  exact ⟨rfl, (LaunchViews.atSite_unique (run.started (Nat.le_of_lt lt)) site L.site one).2⟩

/-- Coverage at a single launch. Both the view and the place reading come
from its frame. The ownership test uses the endpoint's members. -/
abbrev ListedAt (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (end_ start : Machine P) (g : Frame P) (y : StrandId) (k : MemberKey) (a : Access) : Prop :=
  AccessCovered (fun _ _ => views g.point) (fun _ _ => den start g) end_ y k a

theorem chosen_cover {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
    {y : StrandId} {k : MemberKey}
    (h : ∃ z : Machine P × Frame P, Launched c env m k.origin k.site z.1 z.2)
    (cover : ListedAt views den m h.choose.1 h.choose.2 y k a) :
    AccessCovered (viewsAt c views m) (denotesAt c env den m) m y k a := by
  rcases cover with own | ⟨others, external⟩
  · exact .inl own
  refine .inr ⟨others, ?_⟩
  unfold viewsAt
  rw [LaunchViews.launched_point h.choose_spec]
  by_cases imm : a.place.root.immutableB = true
  · rw [ite_eq_left imm] at external ⊢
    exact external
  · rw [ite_eq_right imm] at external ⊢
    obtain ⟨u, mem, outside, mode, unknown | ⟨q, x, place, selected, hit⟩ | ⟨read, q, w, place, word, hit, joint⟩⟩ := external
    · exact ⟨u, mem, outside, mode, .inl unknown⟩
    · exact ⟨u, mem, outside, mode, .inr (.inl ⟨q, x, place, ⟨h, selected⟩, hit⟩)⟩
    · refine ⟨u, mem, outside, mode, .inr (.inr ⟨read, q, w, place, ⟨h, word⟩, hit, ?_⟩)⟩
      rcases joint with none_ | ⟨x, sel, found⟩
      · exact .inl none_
      · exact .inr ⟨x, ⟨h, sel⟩, ⟨h, found⟩⟩

/-- Reduce the trace statement to a single indexed access on a path through
the chosen launch. The original trace cut need not be a turn on that path. -/
theorem memberAccesses_of_indexed {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
    {K : Machine P → Prop} (endpoints : AfterRaceFree c env K)
    (indexed : ∀ (ms : Nat → Machine P) p, RunTo c env ms p → K (ms p) →
      ∀ before s, TraceCut (ms p) before s →
      ∀ t i e a, t < p → AtTurn ms t i e → e.kind = .access a → (ms p).objectReleaseAt i = false →
      ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
        ¬ Race (ms j).trace → y <+: e.origin → ListedAt views den (ms p) (ms j) g y k a) :
    MemberAccessesCovered c env views den := by
  intro m last src reach free step i e a y k seen kind program mem taken under
  obtain ⟨_, recorded⟩ := LaunchViews.members_recorded (reach.tail step) (y, k) mem
  have h := LaunchViews.launched_exists reach free step recorded
  apply chosen_cover h
  have selected := h.choose_spec
  obtain ⟨st, members, cells, next, v, site, first, rest⟩ := selected.passed
  obtain ⟨ms, p, j, run, rfl, lt, start, after⟩ := path_through selected.reached first rest
  obtain ⟨t, tp, event⟩ := turn_of_access run seen kind
  obtain ⟨u, st', f, xs, cs, q, L⟩ := member_launched run mem taken
  have site' : AtSite c (ms j) st h.choose.2 members cells next := by rw [start]; exact site
  have first' : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := by rw [start, after]; exact first
  obtain ⟨rfl, rfl⟩ := launch_index run lt site' first' L selected.origin (by rw [start]; exact selected.count)
  rw [← start]
  exact indexed ms p run (endpoints _ _ src reach free step) _ _ (traceCut reach free step) t i e a tp event kind program _ _ _ _ _ _ y k L
    (by rw [start]; exact selected.raceFree) under

end Kernel.CallProof
