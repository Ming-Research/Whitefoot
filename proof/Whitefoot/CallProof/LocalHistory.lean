module

public import Whitefoot.CallProof.AccessBlocks
public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CalleeInterval
public import Whitefoot.CalleeExecution
public import Whitefoot.SourceLaunches

/-! # The current occurrence on each requested statement history -/

@[expose] public section


namespace Kernel.CallProof.LocalHistory

variable {c : Started SiteCode} {env : Env} {X : Type}
  {row : Machine SourcePt → StrandId → Option X}
  {now : StrandId → Option X} {m : Machine SourcePt}

/-- Retain the supplied statement or callee table along the numbered path. -/
def update (readRow : Machine SourcePt → StrandId → Option X)
    (u : Machine SourcePt) (tab : StrandId → Option X) : StepSource → StrandId → Option X
  | .strand s => stillExecuting tab ((readRow u s).or (tab s)) u s
  | _ => tab

def Log (c : Started SiteCode) (env : Env) (readRow : Machine SourcePt → StrandId → Option X)
    (ms : Nat → Machine SourcePt) (p : Nat) (tab : StrandId → Option X) : Prop :=
  ∃ tables : Nat → StrandId → Option X, tables 0 = (fun _ => none) ∧ tables p = tab ∧
    ∀ i, i < p → ∃ src, stepAt c env (ms i) src = some (ms (i + 1)) ∧
      tables (i + 1) = update readRow (ms i) (tables i) src

def Numbered (c : Started SiteCode) (env : Env) (readRow : Machine SourcePt → StrandId → Option X)
    (u : Machine SourcePt) (tab : StrandId → Option X) : Prop :=
  ∃ ms p, RunTo c env ms p ∧ ms p = u ∧ Log c env readRow ms p tab

theorem push {v : Machine SourcePt} (h : Numbered c env row m now) (src : StepSource)
    (edge : stepAt c env m src = some v) : Numbered c env row v (update row m now src) := by
  obtain ⟨ms, p, run, last, tables, base, done, log⟩ := h
  obtain ⟨ns, ran, final, keep⟩ := append_step run last edge
  let next := fun i => if i ≤ p then tables i else update row m now src
  have old : ∀ i ≤ p, next i = tables i := fun i h => ite_eq_left h
  have top : next (p + 1) = update row m now src := ite_eq_right (by omega)
  refine ⟨ns, p + 1, ran, final, next, (old 0 (Nat.zero_le _)).trans base, top, ?_⟩
  intro i lt
  rw [keep i (by omega), old i (by omega)]
  by_cases h : i = p
  · subst i
    rw [top, done, last, final]
    exact ⟨src, edge, rfl⟩
  · rw [keep (i + 1) (by omega), old (i + 1) (by omega)]
    exact log i (by omega)

theorem number (h : FollowedRuns c env row (fun _ => True) (Machine.start c) (fun _ => none) m now) :
    Numbered c env row m now := by
  induction h with
  | refl =>
    exact ⟨fun _ => Machine.start c, 0, ⟨rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩,
      rfl, fun _ _ => none, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | step s _ _ edge ih => exact push ih (.strand s) edge
  | host src _ other edge ih =>
    cases src with
    | strand s => exact (other s rfl).elim
    | host s => exact push ih (.host s) edge
    | terminate => exact push ih .terminate edge

/-- A launch fixes the physical starter, the successor and the strand
at a given batch index, even if other member frames are on the stack. -/
theorem birthAtLaunch {st : Strand SourcePt} {g : Frame SourcePt}
    {entries cells next} {w : StrandId} {i : Nat} {birth after : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g entries cells next)
    (edge : stepAt c env m (.strand st.id) = some after)
    (born : MemberStarts c env m g i w birth) :
    birth = after ∧ w = g.origin ++ [(m.counts g.origin).started + i] := by
  obtain ⟨other, lookup, head, step⟩ := born.launch
  obtain ⟨callers, frames⟩ := site.2.2.2.1
  have top : g ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have id := StrandOrigins.originsApart reach lookup site.1 (List.mem_of_mem_head? head) top rfl
  rw [id] at step
  have same := Option.some.inj (step.symm.trans (show stepBy c env m st.id = some after from edge))
  subst birth
  refine ⟨rfl, ?_⟩
  obtain ⟨key, mem, fresh, taken, index⟩ := born.member
  obtain ⟨origin, count⟩ :=
    ((LaunchViews.launch_recorded site edge).members (w, key) mem).resolve_left fresh
  change key.origin = g.origin at origin
  change key.site = (m.counts g.origin).sites at count
  obtain ⟨xs, p, j, run, done, lt, before, afterStep⟩ :=
    path_through reach edge (.refl after)
  have present : (w, key) ∈ (xs p).members := by rw [done]; exact mem
  obtain ⟨l, v, f, es, ds, r, L⟩ := member_launched run present taken
  have site' : AtSite c (xs j) st g entries cells next := by rw [before]; exact site
  have edge' : stepAt c env (xs j) (.strand st.id) = some (xs (j + 1)) := by
    rw [before, afterStep]; exact edge
  obtain ⟨turn, frame⟩ := launch_index run lt site' edge' L origin.symm
    (by rw [before, origin, count])
  rw [L.id, ← turn, ← frame, before, index]

#print axioms birthAtLaunch

/-- The machine at which a launch begins lists none of its members. -/
theorem launch_new {c : Started SiteCode} {env : Env} {xs : Nat → Machine SourcePt} {p j : Nat}
    {s : Strand SourcePt} {f : Frame SourcePt} {as : List (SourcePt × List (String × Held))} {cs : List Cell}
    {r : SourcePt} {y : StrandId} {k : MemberKey} (L : MemberLaunch c env xs p j s f as cs r y k) :
    (y, k) ∉ (xs j).members := by
  intro old
  have known : CalleeRows.Known (xs j) :=
    reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) CalleeRows.Known (CalleeRows.Known.initial c)
      (fun _ _ _ _ h step => h.step step) L.begins.begins.running.1
  have := known.used _ old f.origin (((xs j).counts f.origin).started + k.index)
    (by rw [L.id]; exact List.prefix_refl _)
  omega

/-- The launch chosen by the endpoint reading and the requested
run agree on the starter even before the child makes an access. The chosen
one starts the member in a step that records an event. -/
theorem matchBirth {c : Started SiteCode} {env : Env} {xs : Nat → Machine SourcePt} {p j : Nat}
    {s : Strand SourcePt} {f g : Frame SourcePt} {m : Machine SourcePt}
    {as : List (SourcePt × List (String × Held))} {cs : List Cell} {r : SourcePt}
    {y : StrandId} {k : MemberKey} (I : Kernel.AccessComparison.Inputs c env)
    (run : RunTo c env xs p) (mem : (y, k) ∈ (xs p).members)
    (L : MemberLaunch c env xs p j s f as cs r y k)
    (selected : Launched c env (xs p) k.origin k.site m g) :
    m.strand? s.id = some s ∧ f = g ∧ (xs j).counts k.origin = m.counts k.origin ∧
      Kernel.AccessComparison.Meet c env (xs j) m ∧ (y, k) ∉ m.members ∧
      ∃ next, stepAt c env m (.strand s.id) = some next ∧ (y, k) ∈ next.members ∧ stepEvents m next ≠ [] := by
  obtain ⟨st, entries, cells, next, v, site, first, rest⟩ := selected.passed
  obtain ⟨ys, q, l, z, done, lt, start, after⟩ := path_through selected.reached first rest
  have present : (y, k) ∈ (ys q).members := by rw [done]; exact mem
  obtain ⟨u, t, h, bs, ds, b, R⟩ := member_launched z present L.begins.taken
  have site' : AtSite c (ys l) st g entries cells next := by rw [start]; exact site
  have first' : stepAt c env (ys l) (.strand st.id) = some (ys (l + 1)) := by rw [start, after]; exact first
  obtain ⟨rfl, rfl⟩ := launch_index z lt site' first' R selected.origin (by rw [start]; exact selected.count)
  obtain ⟨actor, frame, count, _, _, meet⟩ :=
    Kernel.AccessComparison.compareLaunches I (siteCode_sitesAnyStore c.code) run z done.symm L R
      (by rw [start]; exact selected.raceFree)
  obtain ⟨_, _, turn⟩ := Kernel.AccessComparison.launch_event R
  have begun : stepAt c env (ys l) (.strand s.id) = some (ys (l + 1)) := by
    rw [actor]
    exact R.begins.begins.step
  rw [← start]
  exact ⟨by rw [actor]; exact R.site.1, frame, count, meet, launch_new R, _, begun, R.begins.listed,
    List.ne_nil_of_mem (StrandTrace.mem_events turn.fresh turn.seen)⟩

theorem matchLaunch {c : Started SiteCode} {env : Env} {xs : Nat → Machine SourcePt} {p j : Nat}
    {s : Strand SourcePt} {f g : Frame SourcePt} {m : Machine SourcePt}
    {as : List (SourcePt × List (String × Held))} {cs : List Cell} {r : SourcePt}
    {y : StrandId} {k : MemberKey} (I : Kernel.AccessComparison.Inputs c env)
    (run : RunTo c env xs p) (mem : (y, k) ∈ (xs p).members)
    (L : MemberLaunch c env xs p j s f as cs r y k)
    (selected : Launched c env (xs p) k.origin k.site m g) :
    m.strand? s.id = some s ∧ f = g ∧ (xs j).counts k.origin = m.counts k.origin ∧
      Kernel.AccessComparison.Meet c env (xs j) m :=
  have h := matchBirth I run mem L selected
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Reading all three fields uses the very same chosen machine and frame. -/
private theorem atChoice {Q : Type} {k : MemberKey}
    (den : Machine SourcePt → Frame SourcePt → PlaceReading Q)
    (h : ∃ z : Machine SourcePt × Frame SourcePt, Launched c env m k.origin k.site z.1 z.2) :
    denotesAt c env den m k.origin k.site = den h.choose.1 h.choose.2 := by
  have eq : ∀ (a b : PlaceReading Q), a.place = b.place → a.words = b.words → a.found = b.found → a = b := by
    intro a b
    cases a
    cases b
    intro e w f
    cases e
    cases w
    cases f
    rfl
  apply eq
  · funext i q x
    exact propext ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨h, hit⟩⟩
  · funext i q w
    exact propext ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨h, hit⟩⟩
  · funext i q x w
    exact propext ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨h, hit⟩⟩

/-- Extend only the ordinary history to the endpoint used by denotesAt.
For an isolated computation the table stops at its birth and the suffix
is the ordinary continuation in MemberStart. The incoming edge may be
on a different run. -/
theorem chosenHistory {Q : Type} {last endpoint : Machine SourcePt} {src : StepSource}
    {y : StrandId} {k : MemberKey} (I : Kernel.AccessComparison.Inputs c env)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading Q)
    (hist : FollowedRuns c env row (fun _ => True) (Machine.start c) (fun _ => none) m now)
    (mem : (y, k) ∈ m.members) (taken : k.taken = true)
    (suffix : Reaches c env m endpoint) (reach : Reaches c env (Machine.start c) last)
    (free : ¬ Race last.trace) (edge : stepAt c env last src = some endpoint) :
    ∃ xs p j st f es cs r u,
      RunTo c env xs p ∧ xs p = m ∧ Log c env row xs p now ∧
      MemberLaunch c env xs p j st f es cs r y k ∧
      Launched c env endpoint k.origin k.site u f ∧
      denotesAt c env den endpoint k.origin k.site = den u f ∧
      u.strand? st.id = some st ∧ (xs j).counts k.origin = u.counts k.origin ∧
      Kernel.AccessComparison.Meet c env (xs j) u := by
  obtain ⟨xs, p, run, done, log⟩ := number hist
  subst m
  obtain ⟨ns, q, ran, le, end_, keep⟩ := extend_run suffix run rfl
  subst endpoint
  have present := members_of_reaches (run.started (Nat.le_refl p)) suffix mem
  obtain ⟨_, recorded⟩ := LaunchViews.members_recorded (reach.tail edge) (y, k) present
  have h := LaunchViews.launched_exists reach free edge recorded
  have prior : (y, k) ∈ (ns p).members := by rw [keep p (Nat.le_refl p)]; exact mem
  obtain ⟨j, st, f, es, cs, r, L⟩ := member_launched (ran.before le) prior taken
  obtain ⟨actor, frame, count, meet⟩ :=
    matchLaunch I ran present (L.within (Nat.lt_of_lt_of_le L.begins.lt le)) h.choose_spec
  refine ⟨ns, p, j, st, f, es, cs, r, h.choose.1, ran.before le, keep p (Nat.le_refl p),
    ?_, L, ?_, ?_, actor, count, meet⟩
  · obtain ⟨tables, base, done, edges⟩ := log
    refine ⟨tables, base, done, fun i hi => ?_⟩
    rw [keep i (Nat.le_of_lt hi), keep (i + 1) hi]
    exact edges i hi
  · rw [frame]
    exact h.choose_spec
  · rw [frame]
    exact atChoice (k := k) den h

#print axioms chosenHistory

/-- One indexed occurrence on the path of the requested table. Only
the input and output of this turn are identified with the fixed run. -/
def Occurrence (c : Started SiteCode) (env : Env) (row : Machine SourcePt → StrandId → Option X)
    (now : StrandId → Option X) (launch before after : Machine SourcePt) (st : Strand SourcePt)
    (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
    ∃ ns q l, RunTo c env ns (q + 1) ∧ Log c env row ns q now ∧
      ns q = before ∧ ns (q + 1) = after ∧ MadeAt ns q n s x a ∧
      (∃ es ds r, MemberLaunch c env ns q l st g es ds r y k) ∧
      Kernel.AccessComparison.Meet c env (ns l) launch

/-- Only the fixed launch needs a race-free predecessor. Both tables end
at the actual input machine, so the same step gives the same occurrence. -/
theorem localOccurrence {ms : Nat → Machine SourcePt} {p t n j : Nat}
    {s y : StrandId} {x : ActId} {a : Access} {k : MemberKey}
    {st g entries cells pc} (I : Kernel.AccessComparison.Inputs c env)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (L : MemberLaunch c env ms p j st g entries cells pc y k)
    (jt : j < t) (free : ¬ Race (ms j).trace)
    (h : FollowedRuns c env row (fun _ => True) (Machine.start c) (fun _ => none) (ms t) now) :
    Occurrence c env row now (ms j) (ms t) (ms (t + 1)) st g y k n s x a := by
  obtain ⟨us, q, u, last, log⟩ := number h
  have member := members_of_reaches (run.started L.begins.lt)
    (run.reaches jt (Nat.le_of_lt lt)) L.begins.listed
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨ns, ran, final, keep⟩ := append_step u last step
  have same := (keep q (Nat.le_refl q)).trans last
  have pre := ran.before (Nat.le_succ q)
  obtain ⟨l, z, f, es, ds, r, R⟩ := member_launched pre (y := y) (key := k)
    (by rw [same]; exact member) L.begins.taken
  obtain ⟨rfl, rfl, _, _, _, meet⟩ := Kernel.AccessComparison.compareLaunches I
    (siteCode_sitesAnyStore c.code) pre (run.before (Nat.le_of_lt lt)) same R (L.within jt) free
  refine ⟨ns, q, l, ran, ?_, same, final, ?_, ⟨es, ds, r, R⟩, meet⟩
  · obtain ⟨tables, base, done, edges⟩ := log
    refine ⟨tables, base, done, fun i hi => ?_⟩
    rw [keep i (Nat.le_of_lt hi), keep (i + 1) hi]
    exact edges i hi
  · exact ⟨by rw [same, final]; exact made.listed, by rw [same]; exact made.actor⟩

/-- The same event cut survives another turn of this strand, even
when the interval since the cut already contains multiple accesses. -/
theorem moreOnLastStrand {before : Array Event} {src : StepSource} {v : Machine SourcePt}
    (run : Reaches c env (Machine.start c) m) (cut : TraceCut m before src.concerns)
    (edge : stepAt c env m src = some v) : TraceCut v before src.concerns := by
  have pre := prefix_of_reaches run (.step _ _ _ _ edge (.refl _))
  refine ⟨cut.free, cut.initial.trans pre, ?_⟩
  intro i e a low seen kind
  by_cases old : i < m.trace.size
  · exact cut.suffix i e a low ((getElem?_of_prefix pre old).symm.trans seen) kind
  · obtain ⟨_, listed⟩ := event_access (StrandTrace.mem_events (Nat.le_of_not_gt old) seen) kind
    exact (cause run edge listed).1.symm

/-- A point table can be refined to the machine and strand at which
each retained row began, without changing the supplied execution. -/
def points (tab : CalleeRows.Table) : ExecutingStatements := fun s => (tab s).map Begun.point

theorem refinePoints {start : Machine SourcePt} {tab : CalleeRows.Table}
    {current : ExecutingStatements} {who : StrandId → Prop} {y : StrandId}
    (path : ExecutingRuns c env y who start (points tab) m current) :
    ∃ log, FollowedRuns c env (Machine.beginning? y (y, 0)) who start tab m log ∧
      points log = current := by
  induction path with
  | refl => exact ⟨tab, .refl, rfl⟩
  | host src _ other edge ih =>
    obtain ⟨log, path, rfl⟩ := ih
    exact ⟨log, .host src path other edge, rfl⟩
  | @step u v old s _ allowed edge ih =>
    obtain ⟨log, path, rfl⟩ := ih
    refine ⟨_, .step s path allowed edge, ?_⟩
    funext z
    unfold points stillExecuting
    split
    · cases h : u.ownRow? y s <;> simp [Machine.beginning?, h]
    · rfl

section Statement

variable {y s : StrandId} {tab : CalleeRows.Table} {current : ExecutingStatements}
  {start next : Machine SourcePt} {q : SourcePt}

/-- At a point hit recover the actual completed row. This includes a row
retained across a call, a pending action or a new strand's first turn. -/
private theorem nextRow {e : Env}
    (issued : ∀ b, tab s = some b → CalleeRows.Ran c y (y, 0) b)
    (edge : stepBy c e m s = some next) (hit : (points tab).next y m s = some q) :
    ∃ b, b.point = q ∧ CalleeRows.Ran c y (y, 0) b := by
  unfold ExecutingStatements.next at hit
  cases own : m.ownRow? y s with
  | some p =>
    rw [own] at hit
    have eq : p = q := Option.some.inj hit
    exact ⟨⟨p, m, s⟩, eq, CalleeRows.ran edge (by simp [Machine.beginning?, own])⟩
  | none =>
    rw [own] at hit
    change (tab s).map Begun.point = some q at hit
    obtain ⟨b, kept, eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨b, eq, issued b kept⟩

private theorem savedRow
    (path : FollowedRuns c env (Machine.beginning? y (y, 0)) (fun _ => True)
      (Machine.start c) (fun _ => none) m tab)
    (b : Kernel.Begun) (hit : tab s = some b) : CalleeRows.Ran c y (y, 0) b := by
  have h := CalleeRows.saved path s
  rw [hit] at h
  rcases h.witness with ⟨_, bad⟩ | ⟨w, eq, ran, _⟩
  · cases bad
  · cases Option.some.inj eq
    exact ran

theorem memberRun
    (path : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) m current)
    (edge : stepBy c env m s = some next) (hit : current.next y m s = some q) :
    ∃ b, b.point = q ∧ CalleeRows.Ran c y (y, 0) b := by
  obtain ⟨log, hist, rfl⟩ := refinePoints (tab := fun _ => none) path
  exact nextRow (savedRow hist) edge hit

/-- The active strand may be a descendant of the member whose statement
is requested. Its issuing step can precede the change to solo execution. -/
theorem memberAlone {initial : ExecutingStatements}
    (pre : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) start initial)
    (path : ExecutingRuns c env.solo y (· = s) start initial m current)
    (edge : stepBy c env.solo m s = some next) (hit : current.next y m s = some q) :
    ∃ b, b.point = q ∧ CalleeRows.Ran c y (y, 0) b := by
  obtain ⟨first, ordinary, rfl⟩ := refinePoints (tab := fun _ => none) pre
  obtain ⟨log, solo, rfl⟩ := refinePoints (tab := first) path
  refine nextRow (tab := log) ?_ edge hit
  intro b kept
  have h := CalleeRows.saved solo s
  rw [kept] at h
  rcases h.witness with ⟨z, prior⟩ | ⟨w, eq, ran, _⟩
  · exact savedRow ordinary b prior
  · cases Option.some.inj eq
    exact ran

end Statement

/-- The original target and the physical step are fixed before either
history is supplied. The two tables need not come from the same run. -/
theorem copyHistories {T Q : Type} [DecidableEq T] {J : Judges Q}
    {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt} {p t n j : Nat}
    {s y : StrandId} {x : ActId} {a : Access} {k : MemberKey} {st g entries cells pc}
    {ty : SourceTyping} (inputs : CalleeRows.Inputs c ty) (I : AccessComparison.Inputs c env)
    (end_ : MemberEndpoint c env J view (ms p)) (run : RunTo c env ms p)
    (lt : t < p) (made : MadeAt ms t n s x a) (copy : CopyRoot a.place.root)
    (L : MemberLaunch c env ms p j st g entries cells pc y k)
    (jt : j < t) (free : ¬ Race (ms j).trace) (ys : y <+: s) :
    CopyOrigin (ms t) y s a ∧ stepBy c env (ms t) s = some (ms (t + 1)) ∧
    (∀ current, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) (ms t) current →
      Occurrence c env (fun u z => u.ownRow? y z) current (ms j) (ms t) (ms (t + 1)) st g y k n s x a ∧
      ∃ tab, points tab = current ∧ CalleeRows.Account c (· = env) y (y, 0) (ms t) tab) ∧
    ∀ f, (ms t).CalledBy y s f → ∀ tab,
      FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True) (Machine.start c)
        (fun _ => none) (ms t) tab →
      Occurrence c env (Machine.beginning? y f.act) tab (ms j) (ms t) (ms (t + 1)) st g y k n s x a ∧
      CalleeRows.Account c (· = env) y f.act (ms t) tab ∧
      ∀ b, ((ms t).beginning? y f.act s).or (tab s) = some b → CalleeRows.Executed c y f.act b := by
  obtain ⟨step, origin⟩ := end_.copy_step_origin run L jt lt ys made copy
  refine ⟨origin, step, ?_, ?_⟩
  · intro current path
    obtain ⟨tab, hist, eq⟩ := refinePoints (tab := fun _ => none) path
    exact ⟨localOccurrence I run lt made L jt free path, tab, eq, CalleeRows.accountRun hist⟩
  · intro f called tab path
    exact ⟨localOccurrence I run lt made L jt free path, CalleeRows.accountRun path,
      fun _ hit => inputs.run path called step hit⟩

#print axioms memberRun
#print axioms memberAlone
#print axioms refinePoints
#print axioms copyHistories
#print axioms localOccurrence
#print axioms moreOnLastStrand

end Kernel.CallProof.LocalHistory
