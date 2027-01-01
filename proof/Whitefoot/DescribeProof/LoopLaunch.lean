module

public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.DescribeProof.RunLaunches
public import Whitefoot.CallProof.Launches
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! Recover an ordered installation from its member record on this execution.
Keep the launch turn, including the origin's count before installation. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

open ReadyArrivalsProof

abbrev History := Nat → Machine SourcePt
abbrev Entries := Launch.Entries SourcePt

variable {b : Started SiteCode} {env : Env} {ms : History} {n j : Nat}
  {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {key : MemberKey}

theorem earlier (run : RunTo b env ms n) (ordered : NoneTaken (ms n)) (le : j ≤ n) : NoneTaken (ms j) := by
  induction le with
  | refl => exact ordered
  | @step p lt ih =>
    obtain ⟨src, step⟩ := run.2 p (Nat.lt_succ_self p)
    exact ih (run.before (Nat.le_succ p))
      (ordered.before (run.started (Nat.le_succ p)) (.step _ _ _ src step (.refl _)))

private theorem running (site : AtSite b (ms j) st g es cells next)
    (step : stepBy b env (ms j) st.id = some (ms (j+1))) :
    ∃ fs t evs, Launch.Running b env (ms j) st g fs t evs (.overlap es cells next) := by
  obtain ⟨here, pend, mode, ⟨fs, frames⟩, store, evs, row⟩ := site
  obtain ⟨_, _, hs⟩ := stepBy_next step
  obtain ⟨live, ⟨st', here', active⟩, room⟩ := stepStrand_next_shape hs
  obtain rfl := Option.some.inj (here.symm.trans here')
  exact ⟨fs, store, evs, live, here, active, room, pend, mode, frames, row⟩

/-- A successful launch of a nonempty list cannot have chosen overlap on
an ordered prefix. For an empty list no record would witness that choice. -/
theorem choice (site : AtSite b (ms j) st g es cells next)
    (step : stepBy b env (ms j) st.id = some (ms (j+1)))
    (ordered : NoneTaken (ms (j+1))) (nonempty : es ≠ []) :
    env.overlap g.origin ((ms j).counts g.origin).sites = false := by
  obtain ⟨fs, t, evs, run⟩ := running site step
  apply Bool.eq_false_iff.mpr
  intro taken
  obtain ⟨_, batch, _, all, _⟩ := (Launch.takenExact run taken step).batch
  have pos : 0 < es.length := List.length_pos_iff.mpr nonempty
  have first := Launch.recordAt g.origin ((ms j).counts g.origin).sites true
    ((Launch.prepare (ms j) st.id g.origin t evs).counts g.origin).started 0 es.length 0 pos
  have no := ordered.2 _ (by rw [all, batch.members]; exact List.mem_append_right _ (List.mem_of_getElem? first))
  cases no

/-- The running frame and the key belong to one and the same step. -/
structure Origin (b : Started SiteCode) (env : Env) (ms : History) (j : Nat)
    (st : Strand SourcePt) (g : Frame SourcePt) (es : Entries) (cells : List Cell) (next : SourcePt)
    (y : StrandId) (key : MemberKey) : Prop where
  site : AtSite b (ms j) st g es cells next
  step : stepBy b env (ms j) st.id = some (ms (j+1))
  index : key.index < es.length
  id : y = g.origin ++ [((ms j).counts g.origin).started + key.index]
  origin : key.origin = g.origin
  count : key.site = ((ms j).counts g.origin).sites
  ordered : key.taken = false

theorem origin (run : RunTo b env ms n) (ordered : NoneTaken (ms n)) (mem : (y, key) ∈ (ms n).members) :
    ∃ j < n, ∃ st g es cells next, Origin b env ms j st g es cells next y key := by
  induction n with
  | zero =>
    rw [run.1] at mem
    exact absurd mem List.not_mem_nil
  | succ n ih =>
    by_cases old : (y, key) ∈ (ms n).members
    · obtain ⟨j, lt, found⟩ := ih (run.before (Nat.le_succ n)) (earlier run ordered (Nat.le_succ n)) old
      exact ⟨j, Nat.lt_succ_of_lt lt, found⟩
    obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self n)
    rcases LaunchViews.stepAt_launches step with ⟨_, _, same⟩ | ⟨st, g, es, cells, next, rfl, site, _⟩
    · exact (old (same ▸ mem)).elim
    have step' : stepBy b env (ms n) st.id = some (ms (n+1)) := step
    obtain ⟨fs, t, evs, row⟩ := running site step'
    have starts : ((Launch.prepare (ms n) st.id g.origin t evs).counts g.origin).started =
        ((ms n).counts g.origin).started := by rw [Launch.preparedCount]
    have counted : ∀ flag, (y, key) ∈ Launch.records g.origin ((ms n).counts g.origin).sites flag
        ((ms n).counts g.origin).started 0 es.length →
        key.taken = flag ∧ Origin b env ms n st g es cells next y key := by
      intro flag record
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp record
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      rw [Launch.recordSize] at lt
      rw [Launch.recordAt _ _ _ _ _ _ _ lt, Nat.zero_add] at hi
      obtain ⟨id_, eq⟩ := Prod.mk.inj (Option.some.inj hi)
      have no : key.taken = false := ordered.2 _ mem
      cases eq
      exact ⟨rfl, site, step', lt, id_.symm, rfl, rfl, no⟩
    refine ⟨n, Nat.lt_succ_self _, st, g, es, cells, next, ?_⟩
    cases h : env.overlap g.origin ((ms n).counts g.origin).sites with
    | true =>
      obtain ⟨_, batch, _, all, _⟩ := (Launch.takenExact row h step').batch
      rw [all, batch.members, CallProof.prepared_members, starts] at mem
      exact (counted true ((List.mem_append.mp mem).resolve_left old)).2
    | false =>
      obtain ⟨_, batch, _, all, _⟩ := (Launch.orderedExact row h step').batch
      rw [all, batch.members, CallProof.prepared_members, starts] at mem
      exact (counted false ((List.mem_append.mp mem).resolve_left old)).2

/-- The parameters common to every iteration of a particular launch. -/
structure Range where
  lo : Int
  hi : Int
  binder : String
  entry : SourcePt
  args : Launch.Args

namespace Range

variable (d : Range)

def size := (d.hi - d.lo).toNat

def value (k : Nat) : Held := .owned (.int 64 false (d.lo + k))

def item (k : Nat) : SourcePt × Launch.Args := (d.entry, (d.binder, d.value k) :: d.args)

def entries : Entries := (List.range d.size).map d.item

theorem length : d.entries.length = d.size := by simp [entries]

theorem atIndex {k : Nat} (lt : k < d.size) : d.entries[k]? = some (d.item k) := by
  rw [entries, List.getElem?_map, List.getElem?_range lt]
  rfl

def child (o : StrandId) (start k : Nat) : Frame SourcePt := Launch.childFrame o (start+k) (d.item k)

def stack (o : StrandId) (start : Nat) := Launch.column (Launch.childFrame o) start d.entries

theorem stackAt (o : StrandId) (start : Nat) {k : Nat} (lt : k < d.size) :
    (d.stack o start)[k]? = some (d.child o start k) :=
  Launch.columnAt _ _ (d.atIndex lt)

private theorem tailKeeps (a : ActId) (t : Store) (args : Launch.Args)
    (apart : ∀ x ∈ args, x.1 ≠ d.binder) :
    (args.foldl (fun s x => s.setRoot (.binding a x.1) (some x.2)) t).root? (.binding a d.binder) =
      t.root? (.binding a d.binder) := by
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun z hz => apart z (List.mem_cons_of_mem _ hz))]
    exact Store.root?_setRoot_other _ _ (by simp [Ne.symm (apart x List.mem_cons_self)])

theorem bound (a : ActId) (k : Nat) (apart : ∀ x ∈ d.args, x.1 ≠ d.binder) :
    (bindArgs {} a (d.item k).2).root? (.binding a d.binder) = some (d.value k) := by
  unfold bindArgs item
  rw [List.foldl_cons, d.tailKeeps _ _ _ apart, Store.root?_setRoot_self]

end Range

/-- The exact arguments, first point and suspended continuation from the
successful source row for either form of loop site. -/
def rangeOf (s : SourceSite) (fn : SourceFn) (g : Frame SourcePt) (pi : PosInfo) (first : Arrival)
    (lo hi : Int) : Range :=
  let w := loopMember s.fn fn g.point.inside g.act s.first pi (g.point.refs.map Prod.fst)
  ⟨lo, hi, loopBinder pi.stmt s.first, w.next { fn := s.fn, pos := first.1.1, phase := first.1.2 },
    w.inputs ++ g.point.refs⟩

theorem siteRow_eq {s : SourceSite} {fn : SourceFn} {pi : PosInfo} {first : Arrival}
    {lo hi : Int} {refs : Launch.Args} {inside : Option MemberAt}
    (site : b.code.siteAt g.point = some s) (form : s.form ≠ .run)
    (body : b.code.base.source.fn? s.fn = some fn) (info : posInfo fn s.first = some pi)
    (enter : enterWith fn.body s.first 0 = some first)
    (saved : g.point.caller = some (.launch (some (lo, hi)) refs inside)) :
    Code.rowAt b g.point g.act = Row.finish (.overlap (rangeOf s fn g pi first lo hi).entries
      (s.launchCells b.code.base.params b.code.base.source g.point g.act) (resume g.point.inside s.fn s.first)) := by
  change Code.rowAt b.code g.point g.act = _
  rw [RunLaunches.rowAt_site site]
  cases kind : s.form <;> simp only [siteRow, body, kind, info, enter, saved] at *
  · contradiction
  all_goals rfl

variable {d : Range}

/-- The whole waiting stack and the original installation remain available
together. In particular the binder lookup is in the actual child activation. -/
structure Installed (d : Range) (m u : Machine SourcePt) (st : Strand SourcePt)
    (g : Frame SourcePt) (next : SourcePt) (fs : List (Frame SourcePt)) : Prop where
  launch : Launch.Installed m u g.origin false d.entries [] m.store
  mode : st.mode = .run
  frames : st.frames = g :: fs
  left : u.strand? st.id = some { Launch.tick st with frames := d.stack g.origin (m.counts g.origin).started ++ { g with point := next } :: fs }

theorem install (run : RunTo b env ms n) (ordered : NoneTaken (ms n)) (lt : j < n)
    (site : AtSite b (ms j) st g d.entries cells next)
    (step : stepBy b env (ms j) st.id = some (ms (j+1))) (guard_ : d.lo < d.hi)
    (row : Code.rowAt b g.point g.act = Row.finish (.overlap d.entries cells next)) :
    ∃ fs, Installed d (ms j) (ms (j+1)) st g next fs := by
  have nonempty : d.entries ≠ [] := by
    have pos : 0 < d.size := by unfold Range.size; omega
    exact List.length_pos_iff.mp (by rw [d.length]; exact pos)
  have select := choice site step (earlier run ordered lt) nonempty
  obtain ⟨fs, t, evs, running_⟩ := running site step
  have exec := running_.row
  rw [row, execRow] at exec
  cases exec
  obtain ⟨launch, left⟩ := Launch.orderedLaunch (Launch.reachedValid (run.started (Nat.le_of_lt lt))) running_ select step
  exact ⟨fs, launch, running_.mode, running_.frames, left⟩

theorem Installed.childAt {m u : Machine SourcePt} {fs : List (Frame SourcePt)}
    (h : Installed d m u st g next fs) (apart : ∀ x ∈ d.args, x.1 ≠ d.binder) {k : Nat} (lt : k < d.size) :
    let f := d.child g.origin (m.counts g.origin).started k
    (f.origin, ⟨g.origin, (m.counts g.origin).sites, k, false⟩) ∈ u.members ∧
    f.act ∉ m.store.acts ∧ f.act ∈ u.store.acts ∧
    u.store.root? (.binding f.act d.binder) = some (d.value k) := by
  obtain ⟨record, fresh, live, _⟩ := h.launch.entry k _ (d.atIndex lt)
  have root := h.launch.argsAll k _ (d.atIndex lt) d.binder (by simp)
  exact ⟨record, fresh, live, root.trans (d.bound _ k apart)⟩

end Kernel.DescribeProof.Loop
