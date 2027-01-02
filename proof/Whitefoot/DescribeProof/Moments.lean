module

public import Whitefoot.DescribeProof.Arrivals
public import Whitefoot.DescribeProof.Since

/-!
# What is valid at an arrival was valid at its moment (part L8)

The way to an arrival agrees with a moment after the row the strand left the
activation's last point by (`Moment`), and the machine at the arrival is later.
From the moment on the strand makes only steps it owes (`runs_since`) or waits
for the contexts the activation started (`join_since`), so a reference valid at
the machine was valid at the moment (`moment_from`), and what a binding holds at
the machine it held at the moment, an owned value perhaps with more parts
(`moment_back`).

After a row that joins every started context the moment is the machine right
after the row. Between that machine and the arrival the strand waits, and what it
can read is the same (`joined_since`). An object it does not hold can change
while it waits.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open Others OtherSteps StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The frame a strand executes a row of next is of an activation the strand
began. -/
theorem ready_own {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.act.1 = s := by
  obtain ⟨live, st, found, _, _, _, callers, frames⟩ := ready
  refine (ExitHistory.frame_ids h.landed.arrived live (List.mem_of_find?_eq_some found) f ?_).trans
    (ExitOthers.strand_id found)
  rw [frames]
  exact List.mem_cons_self

/-- The machine right after the row by which a strand left the last point of an
activation before an arrival is made by the strand's own step. -/
theorem left_by {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s f.readAct n earlier g strand store events c) :
    ∃ n1, (n1 :: n :: earlier) <:+ (m :: prior) ∧ stepBy (R.started src start received) env n s = some n1 ∧ n1.ended = none ∧
      ¬ n1.strand? s = n.strand? s := by
  obtain ⟨n1, from_, sub, step, live1, changed⟩ :=
    left_changed ex ⟨row.before, row.ready, row.own, row.last⟩ (arrives_any arrives) ready.1
  refine ⟨n1, sub, ?_, live1, changed⟩
  by_cases same : from_ = .strand s
  · subst same
    exact step
  · have away := not_supplied (R := (w.realized src env start received).run) row.running (ready_away row.ready row.running) step
    exact absurd (record_kept (R := (w.realized src env start received).run) (h.earlier ex row.before).source row.running same away step live1)
      changed

/-- From the machine right after a row that joins every context the activation
started to a machine no later than the strand's next arrival: the strand waits
still, or stands at the point the join goes on at, about to execute its row. It
holds what it held, what it can read is the same, and no reference there is
ended or made. -/
theorem joined_between {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct n earlier g strand store events (.join next)) {n1 : Machine SourcePt}
    (sub : (n1 :: n :: earlier) <:+ (m :: prior)) {y : Machine SourcePt} {before : List (Machine SourcePt)}
    (suby : (y :: before) <:+ (m :: prior)) (after : (n1 :: n :: earlier) <:+ (y :: before)) :
    ∃ st1 z, n1.strand? s = some st1 ∧ y.strand? s = some z ∧ z.holding = st1.holding ∧
      (¬ z.mode = .run ∨ Ready y s { g with children := [], point := next }) ∧
      SameOn (Readable ActOrder.machine.home s st1.holding) n1.store y.store ∧
      ∃ new : List Event, y.trace = n1.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st1.holding) e := by
  obtain ⟨n1', sub', step, _, _⟩ := left_by h ex ready arrives row
  have whole : n1 :: n :: earlier = n1' :: n :: earlier :=
    (List.suffix_of_suffix_length_le sub sub' (by simp)).eq_of_length (by simp)
  obtain rfl := (List.cons.inj whole).1
  have made := h.earlier ex row.before
  have own : g.act = f.readAct := (read_ready made.toLandsAt row.ready).symm.trans row.own
  obtain ⟨st1, callers, found1, mode1, frames1, pend1, going1⟩ := Arrivals.waits_after row.ready row.running row.row step
  have all := Arrivals.joinsAll_of (R := w.realized src env start received) made.source row.ready row.running row.row
  have exy := execution_suffix (m :: prior) y before ex suby
  have livey := RootsLive.runs_before ex ready.1 suby
  obtain ⟨⟨z, foundz, which⟩, same, trace⟩ :=
    Arrivals.join_since (R := w.realized src env start received) found1 going1 pend1 mode1 frames1 (g := { g with children := [] })
      (fun fn j b node point => all fn j b node point) before y exy (h.suffix ex suby).landed after livey fun n2 rest sub2 size there => by
        have shorter : (n2 :: rest) <:+ prior := by
          rcases List.suffix_cons_iff.mp suby with eq | less
          · obtain ⟨_, rfl⟩ := List.cons.inj eq
            exact sub2
          · exact sub2.trans ((List.suffix_cons _ _).trans less)
        refine row.last n2 rest shorter (by simp only [List.length_cons] at size; omega) _ ?_ there
        exact (read_ready (h.earlier ex shorter).toLandsAt there).trans own
  refine ⟨st1, z, found1, foundz, ?_, ?_, same, trace⟩
  · exact which.elim (fun eq => by rw [eq]) fun e => e.2.2.2.1
  · rcases which with rfl | ⟨run, stack, owes, _, open_⟩
    · exact .inl fun run => by cases mode1.symm.trans run
    · exact .inr ⟨livey, z, foundz, open_, owes, run, callers, stack⟩

/-- `joined_between` at the arrival's machine. -/
theorem joined_since {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct n earlier g strand store events (.join next)) {n1 : Machine SourcePt}
    (sub : (n1 :: n :: earlier) <:+ (m :: prior)) :
    ∃ st1 z, n1.strand? s = some st1 ∧ m.strand? s = some z ∧ z.holding = st1.holding ∧
      f = { g with children := [], point := next } ∧ SameOn (Readable ActOrder.machine.home s st1.holding) n1.store m.store ∧
      ∃ new : List Event, m.trace = n1.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st1.holding) e := by
  obtain ⟨st1, z, found1, found, holds, which, rest⟩ :=
    joined_between h ex ready arrives row sub (List.suffix_refl _) sub
  refine ⟨st1, z, found1, found, holds, which.elim (fun no => ?_) fun there => ready_frame ready there, rest⟩
  obtain ⟨_, st, found', _, _, run, _⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans found')
  exact absurd run no

/-- The two facts transported back to the moment of a clause read. -/
def BindingBack {σ : StateSetting} (m : Machine SourcePt) (f : Frame SourcePt) (t : MomentView)
    (ends : List Root) (state : State σ) (x : String) : Prop :=
    (Kernel.refValid m.trace (.binding f.readAct x) = true →
      Kernel.refValid (t.trace.push ⟨[], .scopeEnd (endedIn state f.readAct ends), [], false⟩) (.binding f.readAct x) = true) ∧
    ∀ held, m.store.root? (.binding f.readAct x) = some held →
      RootAlike (t.store.root? (.binding f.readAct x)) (some held)

/-- Only a join needs preservation during the wait for children. -/
def JoinInterval (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ {n earlier g strand store events next} {n1 : Machine SourcePt},
    CallRow R src prior s f.readAct n earlier g strand store events (.join next) →
    (n1 :: n :: earlier) <:+ (m :: prior) →
    ∃ st1, n1.strand? s = some st1 ∧ SameOn (Readable ActOrder.machine.home s st1.holding) n1.store m.store ∧
      ∃ new : List Event, m.trace = n1.trace ++ new.toArray ∧
        ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s st1.holding) e

/-- Facts about the suffix from the row to its next arrival. -/
structure MomentSteps (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : Prop where
  mine : f.readAct.1 = s
  reads : ∀ {u : Machine SourcePt} {xs} {st : Strand SourcePt} {g : Frame SourcePt},
    (u :: xs) <:+ (m :: prior) → u.strand? s = some st → g ∈ st.frames → g.readAct = g.act
  leaves : ∀ {u xs g st store events c}, CallRow R src prior s f.readAct u xs g st store events c →
    u.record = true ∧ u.unrecorded = u ∧ ∃ v, (v :: u :: xs) <:+ (m :: prior) ∧ stepBy (R.started src start received) env u s = some v
  running : ∀ {u : Machine SourcePt} {xs : List (Machine SourcePt)} {st : Strand SourcePt} {g : Frame SourcePt} {callers},
    u.strand? s = some st → st.mode = .run → st.frames = g :: callers →
    g.act = f.readAct → (u :: xs) <:+ (m :: prior) →
    (∀ n rest, (n :: rest) <:+ prior → xs.length ≤ rest.length → ∀ h, h.act = f.readAct → ¬ Ready n s h) →
    ∃ st', m.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ b, RootSince (.binding f.readAct b) st.pending st'.pending u.store m.store) ∧
      ∃ new : List Event, m.trace = u.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere f.readAct e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk
  joined : JoinInterval R src m prior s f

/-- The view of a scope exit replays a subset of the recorded
consumptions and scope ends. Only the binding in question must not
be rebound between the exit step and the later reading. -/
theorem exit_valid {m n n1 : Machine SourcePt} {s : StrandId} {act owner : ActId} {x : String}
    {store : Store} {events : List RowEvent} {names : List String}
    {strand : Strand SourcePt} {rel : List (Place × (Owned → List ObjId))}
    {scopes new : List Event} {σ : StateSetting} (record : n.record = true)
    (trace1 : n1.trace = (n.afterRow s store events).trace ++ scopes.toArray)
    (trace2 : m.trace = n1.trace ++ new.toArray)
    (quiet1 : ∀ e ∈ scopes, Unbinding e)
    (quiet2 : ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ .binding act x)
    (scopeEnds : names ≠ [] → ∃ e ∈ scopes, e.kind = .scopeEnd (names.map (Root.binding owner)))
    (own : names ≠ [] → owner = act)
    (owed : ∀ z ∈ rel, ∃ e ∈ new,
      e.kind = .access { kind := .consume, place := z.1.redirectBy strand.reach.redirect })
    (state : State σ) (left : List Root)
    (now : Kernel.refValid m.trace (.binding act x) = true) :
    Kernel.refValid ((n.afterRow s store (events ++ owedConsumes strand.reach left rel)).trace.push
      ⟨[], .scopeEnd (endedIn state act (names.map (Root.binding act))), [], false⟩) (.binding act x) = true := by
  have whole : m.trace = (n.afterRow s store events).trace ++ (scopes ++ new).toArray := by
    rw [trace2, trace1, Array.append_assoc]
    simp
  rw [whole] at now
  obtain ⟨old, spared⟩ := valid_since (scopes ++ new) _ (fun e he q ts b kind => by
    rcases List.mem_append.mp he with he | he
    · exact (quiet1 e he q ts b kind).elim
    · exact quiet2 e he q ts b kind) now
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
  have spared := spared i ts base last
  have joined : ∀ (T : Array Event) (A : List Event) (e : Event),
      (T ++ A.toArray).push e = T ++ (A ++ [e]).toArray := by
    intro T A e
    apply Array.ext'
    simp
  rw [afterRow_more record, joined]
  refine (valid_quiet _ _ last fun e he => ?_).mpr ⟨old, fun e he => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      intro _ _ _ kind
      cases kind
    · rw [List.mem_singleton.mp he]
      intro _ _ _ kind
      cases kind
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      refine ⟨?_, Creation.completes_none fun _ kind => by cases kind⟩
      obtain ⟨e', he', kind⟩ := owed z (List.mem_filter.mp hz).1
      refine spares_kind (e := e') (by rw [kind]; rfl) (spared e' (List.mem_append_right _ he') ?_).1
      intro _ _ _ binds
      rw [kind] at binds
      cases binds
    · rw [List.mem_singleton.mp he]
      refine ⟨?_, Creation.completes_none fun _ kind => by cases kind⟩
      by_cases some_ : names = []
      · subst some_
        exact spares_none rfl
      · obtain ⟨e', he', kind⟩ := scopeEnds some_
        refine spares_scopes kind rfl (fun y hy => ?_)
          (spared e' (List.mem_append_left _ he') (quiet1 e' he')).1
        rw [own some_]
        exact (List.mem_filter.mp hy).1

/-- A binding of the activation at an arrival's machine and at its moment.

- A reference valid at the machine was valid at the moment, with the ends of
  the scopes that a state on the way has no more.
- What the binding holds at the machine it held at the moment, or both hold an
  owned value. -/
theorem moment_back_of_steps {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} (h : MomentSteps R src env start received m prior s f) (ready : Ready m s f)
    {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) (state : State (R.setting src)) (x : String) :
    BindingBack m f t ends state x := by
  have coming : ∀ (n : Machine SourcePt) (rest : List (Machine SourcePt)), (n :: rest) <:+ prior → ∀ g : Frame SourcePt,
      Ready n s g → g.readAct = g.act := by
    rintro n rest sub g ⟨_, st, found, _, _, _, _, frames⟩
    exact h.reads (sub.trans (List.suffix_cons _ _)) found (by rw [frames]; exact List.mem_cons_self)
  -- A moment whose trace the machine's goes on from, no scope left to end.
  have plain : ∀ (t : Array Event) (new : List Event), m.trace = t ++ new.toArray →
      (∀ e ∈ new, Elsewhere f.readAct e) → Kernel.refValid m.trace (.binding f.readAct x) = true →
      Kernel.refValid (t.push ⟨[], .scopeEnd (endedIn state f.readAct []), [], false⟩) (.binding f.readAct x) = true := by
    intro t new trace quiet now
    rw [trace] at now
    obtain ⟨old, _⟩ := valid_since new t (fun e he q ts b kind => quiet e he q ts b kind x) now
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
    have silent : Unbinding (⟨[], .scopeEnd (endedIn state f.readAct []), [], false⟩ : Event) := fun _ _ _ kind => by
      cases kind
    exact Creation.valid_push last old _ (last_unbinding silent) (spares_none rfl)
      (Creation.completes_none fun _ kind => by cases kind)
  rcases moment with ⟨_, rfl, rfl⟩ | ⟨n, earlier, g, strand, store, events, c, row, what⟩
  · exact ⟨plain m.trace [] (by simp) fun _ he => (by cases he), fun _ there => .inl there⟩
  by_cases exits : ∃ names rel next, c = .scopeExit names rel next
  · obtain ⟨names, rel, next, rfl⟩ := exits
    obtain ⟨rfl, rfl⟩ := what
    obtain ⟨record, bare, n1, sub, mine⟩ := h.leaves row
    have own : g.act = f.readAct := (coming n earlier row.before g row.ready).symm.trans row.own
    obtain ⟨st1, callers, found1, mode1, frames1, due1, store1, scopes, trace1, quiet1, scopeEnds⟩ :=
      exit_step record bare row.ready row.running row.row mine
    have owes : ∀ x ∈ rel, Pending.release (x.1.redirectBy strand.reach.redirect) x.2 ∈ st1.pending := fun x mem => by
      rw [due1]
      exact List.mem_map.mpr ⟨x, mem, rfl⟩
    obtain ⟨st2, found2, _, _, since, new, trace2, quiet2, owed⟩ :=
      h.running found1 mode1 frames1 own sub
        fun n2 rest sub2 size g2 own2 there => row.last n2 rest sub2 (by simp only [List.length_cons] at size; omega) g2
          ((coming n2 rest sub2 g2 there).trans own2) there
    have nothing : st2.pending = [] := by
      obtain ⟨_, z, hz, _, pending, _⟩ := ready
      obtain rfl := Option.some.inj (found2.symm.trans hz)
      exact pending
    obtain ⟨left, shape, emptied⟩ : ∃ left,
        (R.leftView src n s f strand.reach store events (names.map (Root.binding f.readAct)) rel).trace =
          (n.afterRow s store (events ++ owedConsumes strand.reach left rel)).trace ∧
        (R.leftView src n s f strand.reach store events (names.map (Root.binding f.readAct)) rel).store =
          store.emptied ((RowEvent.accesses (owedConsumes strand.reach left rel)).map (·.place)) := ⟨_, rfl, rfl⟩
    refine ⟨fun now => ?_, fun held there => ?_⟩
    rotate_left
    · have since := since x
      rw [store1, nothing] at since
      have alike := since.held.resolve_left fun none_ => by
        rw [there] at none_
        cases none_
      rw [emptied]
      rw [there] at alike
      refine (emptied_alike _ store fun p hp whole => ?_).symm.trans alike
      obtain ⟨z, hz, eq⟩ := owed_places hp
      have due := owes z hz
      rw [← eq, whole] at due
      rcases since.released _ due with due | none_
      · cases due
      · rw [there] at none_
        cases none_
    rw [shape]
    refine exit_valid (strand := strand) (rel := rel) record trace1 trace2 quiet1 (fun e he q ts b kind => quiet2 e he q ts b kind x) scopeEnds (fun _ => own) ?_ state left now
    intro z hz
    rcases owed _ _ (owes z hz) with due | made
    · rw [nothing] at due
      cases due
    exact made
  by_cases joins : ∃ next, c = .join next
  · obtain ⟨next, rfl⟩ := joins
    obtain ⟨rfl, n1, sub, rfl⟩ := what
    obtain ⟨_, _, same, new, trace, apart⟩ := h.joined row sub
    have mine := h.mine
    exact ⟨plain n1.trace new trace fun e he q ts b kind y eq => (apart e he).1 q ts b kind (by rw [eq]; exact mine),
      fun held there => .inl (((same.root (.binding f.readAct x) mine).symm.trans there))⟩
  · have what : ends = [] ∧ ∃ n' later, (n' :: later) <:+ (m :: prior) ∧ earlier.length < later.length ∧
        Reader.RunsIn n' s f.readAct ∧
        (∀ x between, (x :: between) <:+ (m :: prior) → earlier.length < between.length →
          between.length < later.length → ¬ Reader.RunsIn x s f.readAct) ∧ t = n'.view := by
      split at what
      · exact absurd ⟨_, _, _, rfl⟩ exits
      · exact absurd ⟨_, rfl⟩ joins
      · exact what
    obtain ⟨rfl, n', later, sub, after, ⟨st, g', callers, found, mode, frames, read⟩, _, rfl⟩ := what
    have own : g'.act = f.readAct := by
      rw [← h.reads (g := g') sub found (by rw [frames]; exact List.mem_cons_self), read]
    obtain ⟨_, _, _, _, since, new, trace, quiet, _⟩ :=
      h.running found mode frames own sub
        fun n2 rest sub2 size g2 own2 there => row.last n2 rest sub2 (by omega) g2
          ((coming n2 rest sub2 g2 there).trans own2) there
    refine ⟨plain n'.trace new trace quiet, fun held there => ?_⟩
    have alike := (since x).held.resolve_left fun none_ => by
      rw [there] at none_
      cases none_
    rw [there] at alike
    exact alike

theorem moment_back {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) (state : State (R.setting src)) (x : String) :
    BindingBack m f t ends state x := by
  refine moment_back_of_steps (env := env) (received := received) ⟨?_, ?_, ?_, ?_, ?_⟩ ready moment state x
  · rw [read_ready h ready]
    exact ready_own h ready
  · intro u xs st g sub found mem
    exact read_own (h.suffix ex sub) found mem
  · intro u xs g st store events c row
    obtain ⟨v, sub, step, _, _⟩ := left_by h ex ready arrives row
    exact ⟨ExitHistory.recording (h.earlier ex row.before).source,
      SeqRun.ReachedOver.unrecorded (h.earlier ex row.before).source, v, sub, step⟩
  · intro u xs st g callers found mode frames own sub none_
    exact runs_since (R := w.realized src env start received) found mode frames own prior m ex h.landed sub ready.1 none_
  · intro n earlier g strand store events next n1 row sub
    obtain ⟨st1, _, found, _, _, _, same, rest⟩ := joined_since h ex ready arrives row sub
    exact ⟨st1, found, same, rest⟩

/-- Validity at the earlier moment needs only the binding transport
for this arrival and the reading of validity from the trace. -/
theorem moment_from_at (validity : ReadsTrace (R.setting src) (R.history src))
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {t : MomentView} {ends : List Root} {a : ArrivalAt (R.setting src)}
    (back : ∀ state : State (R.setting src), ∀ x, BindingBack m f t ends state x)
    (valid : R.ValidIn src f.readAct t ends (SPt.of f.point) a) :
    R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f) := by
  intro state at_ x hx now
  have here : (R.setting src).refValid a.history (.binding f.readAct x.1) =
      Kernel.refValid (t.trace.push ⟨[], .scopeEnd (endedIn state f.readAct ends), [], false⟩) (.binding f.readAct x.1) :=
    beq_iff_eq.mp (List.all_eq_true.mp (valid state at_).2.1 x hx)
  rw [here]
  have now : (R.setting src).refValid (R.history src m.trace) (.binding f.readAct x.1) = true := now
  rw [(validity m.trace (.binding f.readAct x.1)).1] at now
  exact (back state x.1).1 now

/-- A reference of the state's roots that is valid at an arrival's machine is
valid at each arrival that counts references as its moment does. -/
theorem moment_from {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) {a : ArrivalAt (R.setting src)}
    (valid : R.ValidIn src f.readAct t ends (SPt.of f.point) a) :
    R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f) := by
  exact moment_from_at h.validity (moment_back h ex ready arrives moment) valid

end DescribeProof
end Kernel
